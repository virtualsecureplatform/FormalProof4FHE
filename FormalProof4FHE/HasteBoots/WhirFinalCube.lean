module
public import FormalProof4FHE.HasteBoots.WhirNttBlocks
public import FormalProof4FHE.HasteBoots.WhirStageWire
public import FormalProof4FHE.HasteBoots.WhirSharedSumcheck

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFinalCube
noncomputable section
open WhirGoldFour (K)
open WhirPulled (Lane lift)
open WhirLiftSource (Pairs Mat)
open WhirStageRows (Stage Query forms)
open WhirVirtualNTT (Slot block weights transpose forward)
open ConcreteNTTGoldTable (Table newTable)
open WhirSharedSumcheck (fold folds)
open Finset hiding fold
variable {p r h : ℕ}

abbrev Vec (p : ℕ) := Lane p → K

def row (u : Vec p) (m : Mat p) : Vec p := fun j => ∑ i, u i * lift (m i j)

/-- Reverse pair expansion in native address order, extended by zero. -/
def rows : Pairs p → Vec p → ℕ → Vec p
  | [],u,b => if b = 0 then u else 0
  | q::qs,u,b => row (rows qs u (b/2)) (q (decide (b%2 = 1)))

theorem even (q : Bool → Mat p) (qs : Pairs p) (u : Vec p) (b : ℕ) :
    rows (q::qs) u (2*b) = row (rows qs u b) (q false) := by
  rw [rows,show 2*b/2 = b by omega,show 2*b%2 = 0 by omega]
  rfl

theorem odd (q : Bool → Mat p) (qs : Pairs p) (u : Vec p) (b : ℕ) :
    rows (q::qs) u (2*b+1) = row (rows qs u b) (q true) := by
  rw [rows,show (2*b+1)/2 = b by omega,show (2*b+1)%2 = 1 by omega]
  rfl

theorem at_index (qs : Pairs p) (u : Vec p) (x : MatrixFold.Cube qs.length) (j : Lane p) :
    rows qs u (FlatMatrixFold.index _ x).val j =
      ∑ i, u i * lift (MatrixFold.weight qs x i j) := by
  induction qs generalizing j with
  | nil =>
    have addr : (FlatMatrixFold.index 0 x).val = 0 := by
      have lt := (FlatMatrixFold.index 0 x).isLt
      simp only [pow_zero] at lt
      exact Nat.eq_zero_of_le_zero (by omega)
    simp [rows,MatrixFold.weight,Matrix.one_apply]
  | cons q qs ih =>
    obtain ⟨bit,x⟩ := x
    erw [FlatMatrixFold.index_succ_val bit x]
    cases bit <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,even,odd,row,
      ih x,MatrixFold.weight,Matrix.mul_apply,map_sum,map_mul,mul_sum,sum_mul,mul_assoc] <;>
      rw [sum_comm]

theorem outside (qs : Pairs p) (u : Vec p) (b : ℕ) (hb : 2^qs.length ≤ b) :
    rows qs u b = 0 := by
  induction qs generalizing b with
  | nil => rw [rows,ite_eq_right (by simp at hb; omega)]
  | cons q qs ih =>
    rw [List.length_cons,pow_succ] at hb
    rw [rows,ih _ (by omega)]
    funext j
    simp [row]

def start (gamma : K) (a : ℕ) : Vec p := fun i => gamma ^ (a*(4+p)+i.val)

theorem lane_read (q : Query p) (i j : Lane p) (b : ℕ) :
    WhirJointWeights.lane q.xs q.fit i (b*(4+p)+j.val) =
      ∑ x : MatrixFold.Cube q.xs.length,
        if (FlatMatrixFold.index _ x).val = b then lift (MatrixFold.weight q.xs x i j) else 0 := by
  apply sum_congr rfl
  intro x _
  have loc (k : Lane p) : (WhirJointSource.offset q.fit x k).val = b*(4+p)+j.val ↔
      (FlatMatrixFold.index _ x).val = b ∧ k = j := by
    unfold WhirJointSource.offset
    dsimp only
    constructor
    · intro h
      have w : 0 < 4+p := by omega
      have d := congrArg (· / (4+p)) h
      rw [Nat.mul_comm _ (4+p),Nat.mul_comm b,Nat.mul_add_div w,Nat.mul_add_div w,
        Nat.div_eq_of_lt k.isLt,Nat.div_eq_of_lt j.isLt,add_zero,add_zero] at d
      rw [d] at h
      exact ⟨d,Fin.ext (Nat.add_left_cancel h)⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp only [loc,and_true]
  · intro k _ ne
    simp [loc,ne]

theorem query_row (q : Query p) (u : Vec p) (b : ℕ) (j : Lane p) :
    (∑ i, u i * WhirJointWeights.lane q.xs q.fit i (b*(4+p)+j.val)) =
      rows q.xs u b j := by
  simp only [lane_read]
  by_cases hb : b < 2^q.xs.length
  · let x := (FlatMatrixFold.index q.xs.length).symm ⟨b,hb⟩
    have eq : (FlatMatrixFold.index _ x).val = b := by simp [x]
    conv_rhs => rw [← eq,at_index]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · rw [ite_eq_left eq]
    · intro y _ ne
      exact ite_eq_right fun e => ne ((FlatMatrixFold.index _).injective (Fin.ext (e.trans eq.symm)))
  · rw [outside _ _ _ (le_of_not_gt hb)]
    have ne (x : MatrixFold.Cube q.xs.length) : (FlatMatrixFold.index _ x).val ≠ b :=
      ne_of_lt ((FlatMatrixFold.index _ x).isLt.trans_le (le_of_not_gt hb))
    simp [ne]

theorem compressed (s : Stage p r h) (gamma : K) (b : ℕ) (j : Lane p) :
    WhirJointWeights.compress (forms s) gamma (b*(4+p)+j.val) =
      ∑ a : Fin s.count, rows (s.query a).xs (start gamma a.val) b j := by
  unfold WhirJointWeights.compress WhirAuxLinear.combine
  rw [← (WhirStageRows.index s).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  simp only [forms,Equiv.symm_apply_apply,WhirStageRows.exponent]
  exact query_row _ _ _ _

theorem pair_sum (N : ℕ) (f : ℕ → K) :
    ∑ i ∈ range (N*2), f i = ∑ i ∈ range N, (f (2*i) + f (2*i+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_succ _ (n*2+1),sum_range_succ _ (n*2),ih,
      sum_range_succ,Nat.mul_comm n,add_assoc]

def dot (a b : Vec p) := ∑ j, a j * b j
def col (m : Mat p) (z : Vec p) : Vec p := fun i => ∑ j, z j * lift (m i j)

theorem dual (u z : Vec p) (m : Mat p) : dot (row u m) z = dot u (col m z) := by
  simp only [dot,row,col,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def cells : Pairs p → (ℕ → Vec p) → Vec p
  | [],z => z 0
  | q::qs,z => cells qs (fun b =>
    col (q false) (z (2*b)) + col (q true) (z (2*b+1)))

theorem contract (low rest : Pairs p) (u : Vec p) (z : ℕ → Vec p) (b : ℕ) :
    (∑ i ∈ range (2^low.length), dot (rows (low++rest) u (2^low.length*b+i)) (z i)) =
      dot (rows rest u b) (cells low z) := by
  induction low generalizing z with
  | nil => simp [cells]
  | cons q qs ih =>
    simp only [List.length_cons,pow_succ,List.cons_append,cells]
    rw [pair_sum,← ih]
    apply sum_congr rfl
    intro i _
    rw [show 2^qs.length*2*b+2*i = 2*(2^qs.length*b+i) by ring,
      show 2^qs.length*2*b+(2*i+1) = 2*(2^qs.length*b+i)+1 by ring,even,odd,dual,dual]
    simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

def combined (q : Bool → Mat p) (a : K) (z : Vec p) : Vec p :=
  fun i => (1-a)*col (q false) z i + a*col (q true) z i

theorem combine_eq (q : Bool → Mat p) (qs : Pairs p) (a : K) (u z : Vec p) :
    fold (fun b => dot (rows (q::qs) u b) z) a =
      fun b => dot (rows qs u b) (combined q a z) := by
  funext b
  rw [fold,even,odd,dual,dual]
  simp only [combined,dot,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def finish : List K → Pairs p → Vec p → ℕ → Vec p → K
  | [],qs,u,b,z => dot (rows qs u b) z
  | a::as,q::qs,u,b,z => finish as qs u b (combined q a z)
  | a::as,[],u,b,z => (1-a)*finish as [] u b z

theorem finish_eq (as : List K) (qs : Pairs p) (u z : Vec p) :
    folds as (fun b => dot (rows qs u b) z) = fun b => finish as qs u b z := by
  induction as generalizing qs z with
  | nil => rfl
  | cons a as ih =>
    cases qs with
    | cons q qs => rw [folds,combine_eq,ih]; rfl
    | nil =>
      have step : fold (fun b => dot (rows [] u b) z) a =
          fun b => (1-a)*dot (rows [] u b) z := by
        funext b
        by_cases hb : b = 0
        · subst b
          simp [fold,rows,dot]
          ring
        · simp [fold,rows,dot,hb]
      have scale (xs : List K) (w : ℕ → K) : folds xs (fun b => (1-a)*w b) =
          fun b => (1-a)*folds xs w b := by
        induction xs generalizing w with
        | nil => rfl
        | cons x xs i =>
          have e : fold (fun b => (1-a)*w b) x = fun b => (1-a)*fold w x b := by
            funext b; unfold fold; ring
          rw [folds,e,i,folds]
      rw [folds,step,scale,ih]
      rfl

def eqVec : List K → ℕ → K
  | [],_ => 1
  | a::as,i => eqVec as (i/2) * (if i%2 = 0 then 1-a else a)

theorem fold_eq (xs : List K) (w : ℕ → K) (b : ℕ) :
    folds xs w b = ∑ i ∈ range (2^xs.length), w (2^xs.length*b+i)*eqVec xs i := by
  induction xs generalizing w with
  | nil => simp [folds,eqVec]
  | cons x xs ih =>
    rw [folds,ih,List.length_cons,pow_succ,pair_sum]
    apply sum_congr rfl
    intro i _
    rw [eqVec,eqVec,show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega,
      show 2*i%2 = 0 by omega,show (2*i+1)%2 = 1 by omega,ite_eq_left rfl,
      ite_eq_right (by decide : (1:ℕ) ≠ 0),fold,
      show 2^xs.length*2*b+2*i = 2*(2^xs.length*b+i) by ring,
      show 2^xs.length*2*b+(2*i+1) = 2*(2^xs.length*b+i)+1 by ring]
    ring

theorem folds_append (xs ys : List K) (w : ℕ → K) :
    folds (xs++ys) w = folds ys (folds xs w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih => exact ih (fold w a)

theorem blocks_sum (N : ℕ) (f : ℕ → K) :
    ∑ i ∈ range (N*(4+p)), f i = ∑ b ∈ range N, ∑ j : Lane p, f (b*(4+p)+j.val) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun i => f (n*(4+p)+i))]


open NativeGoldNttInverse (word encode encode_len encode_read)
open WhirVirtualNTT (rootWord embed node)
open NativeFields (Goldilocks)

def scalarForward {n : ℕ} (t : Table) (w : Slot n → Goldilocks) (i : Slot n) :=
  NativeGoldNttMeaning.view (NativeGoldNtt.depthFirst n 0 0
    (NativeGoldNtt.twiddles n (word (t.root.val : Goldilocks))) (encode w)) i.val

theorem scalar_eq {n : ℕ} {t : Table} (built : newTable n = .created t)
    (w : Slot n → Goldilocks) (i : Slot n) :
    scalarForward t w i =
      ∑ j : Slot n, w j * NTTButterfly.nodes n (t.root.val : Goldilocks) i ^ j.val := by
  let root := word (t.root.val : Goldilocks)
  have eq := NativeGoldNttMeaning.depthFirst_value n root (encode w) (encode_len _)
  rw [show NativeGoldSolinas.value root = (t.root.val : Goldilocks) from
    NativeGoldNttInverse.value_word _,NTTButterfly.negacyclic_evaluation _ _
      (ConcreteNTTGoldTable.root_primitive _ _ built),funext (encode_read w)] at eq
  have e := congrArg (fun ys => ys[i.val]?) eq
  rw [List.getElem?_map,List.getElem?_eq_getElem (by
    rw [NativeGoldNtt.depthFirst_length _ _ _ _ _ (encode_len _)]; exact i.isLt),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn,
    Option.map_some] at e
  unfold scalarForward NativeGoldNttMeaning.view
  rw [List.getElem?_eq_getElem (by
    rw [NativeGoldNtt.depthFirst_length _ _ _ _ _ (encode_len _)]; exact i.isLt),Option.getD_some]
  exact Option.some.inj e

def forwardExt {n : ℕ} (t : Table) (w : Slot n → K) (i : Slot n) :=
  ∑ d, scalarForward t (fun j => WhirGoldFour.basis.repr (w j) d) i • WhirGoldFour.basis d

theorem forward_eq {n : ℕ} {t : Table} (built : newTable n = .created t)
    (w : Slot n → K) : forwardExt t w = forward t w := by
  funext i
  simp only [forwardExt,scalar_eq built,Algebra.smul_def,forward,node,map_mul,map_sum,
    map_pow,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [← WhirGoldFour.basis.sum_repr (w j)]
  simp only [sum_mul,Algebra.smul_def]
  exact sum_congr rfl fun _ _ => by ring

def transformed (t : Table) (xs : List K) (i : ℕ) : K :=
  if h : i < 2^xs.length then forwardExt t (fun j : Slot xs.length => eqVec xs j.val) ⟨i,h⟩ else 0

theorem adjoint_fold (xs : List K) (t : Table) (built : newTable xs.length = .created t)
    (w : ℕ → K) (b : ℕ) :
    folds xs (weights (some (2^xs.length)) w) b =
      ∑ i ∈ range (2^xs.length), w (2^xs.length*b+i) * transformed t xs i := by
  rw [fold_eq,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  have h := WhirVirtualNTT.adjoint t (fun j : Slot xs.length => eqVec xs j.val)
    (block xs.length w b)
  rw [← WhirVirtualNTT.at_block built] at h
  simp only [block] at h
  simp only [transformed,forward_eq built,dite_eq_left (Fin.isLt _)]
  simpa only [mul_comm] using h.symm

def polyColumn (t : Table) (xs : List K) (c : ℕ) : Vec p :=
  fun j => transformed t xs (c*(4+p)+j.val)

def right (t : Table) (xs : List K) (k : ℕ) (q : Query p) :=
  cells (q.xs.take k) (polyColumn t xs)

theorem poly_fold (s : Stage p r h) (gamma : K) (xs : List K) (t : Table)
    (built : newTable xs.length = .created t) (k : ℕ)
    (size : 2^xs.length = 2^k*(4+p)) (fit : ∀ i, k ≤ (s.query i).xs.length) (b : ℕ) :
    folds xs (weights (some (2^xs.length)) (WhirJointWeights.compress (forms s) gamma)) b =
      ∑ a : Fin s.count, dot (rows ((s.query a).xs.drop k) (start gamma a.val) b)
        (right t xs k (s.query a)) := by
  rw [adjoint_fold xs t built, size,blocks_sum]
  have addr (c j : ℕ) :
      2^k*(4+p)*b+(c*(4+p)+j) = (2^k*b+c)*(4+p)+j := by ring
  simp only [addr,compressed,sum_mul]
  conv_lhs => enter [2,c]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  let q := s.query a
  have e := contract (q.xs.take k) (q.xs.drop k) (start gamma a.val)
    (polyColumn t xs) b
  rw [List.length_take,min_eq_left (fit a),List.take_append_drop] at e
  exact e

theorem folds_sum {ι : Type} [Fintype ι] (ys : List K) (v : ι → ℕ → K) (b : ℕ) :
    folds ys (fun j => ∑ i, v i j) b = ∑ i, folds ys (v i) b := by
  simp only [fold_eq,sum_mul]
  rw [sum_comm]

/-- The fast branch evaluates a single forward NTT shared by all queries.
The remaining columns use the prefix of challenges after the polynomial. -/
def fast (s : Stage p r h) (gamma : K) (xs ys : List K) (t : Table) (k b : ℕ) :=
  ∑ a : Fin s.count, finish ys ((s.query a).xs.drop k) (start gamma a.val) b
    (right t xs k (s.query a))

theorem fast_eq (s : Stage p r h) (gamma : K) (xs ys : List K) (t : Table)
    (built : newTable xs.length = .created t) (k : ℕ)
    (size : 2^xs.length = 2^k*(4+p)) (fit : ∀ i, k ≤ (s.query i).xs.length) (b : ℕ) :
    folds (xs++ys) (weights (some (2^xs.length)) (WhirJointWeights.compress (forms s) gamma)) b =
      fast s gamma xs ys t k b := by
  rw [folds_append,funext (poly_fold s gamma xs t built k size fit)]
  rw [folds_sum ys (fun a : Fin s.count => fun j =>
    dot (rows ((s.query a).xs.drop k) (start gamma a.val) j) (right t xs k (s.query a)))]
  simp only [finish_eq,fast]

def laneColumn (xs : List K) : Vec p := fun j => eqVec xs j.val

theorem plain_fold (s : Stage p r h) (gamma : K) (xs : List K)
    (size : 2^xs.length = 4+p) (b : ℕ) :
    folds xs (WhirJointWeights.compress (forms s) gamma) b =
      ∑ a : Fin s.count, dot (rows (s.query a).xs (start gamma a.val) b) (laneColumn xs) := by
  rw [fold_eq,size,← Fin.sum_univ_eq_sum_range]
  simp only [Nat.mul_comm (4+p) b,compressed,sum_mul]
  rw [sum_comm]
  rfl

def scale (ys : List K) := (ys.map (fun a => 1-a)).prod

def column : List K → Pairs p → Vec p → Vec p
  | a::as,q::qs,z => column as qs (combined q a z)
  | _,_,z => z

theorem scale_eq (ys : List K) (qs : Pairs p) (u z : Vec p) (b : ℕ) :
    finish ys qs u b z =
      scale (ys.drop qs.length) * dot (rows (qs.drop ys.length) u b) (column ys qs z) := by
  induction ys generalizing qs z with
  | nil => simp [finish,scale,column]
  | cons a ys ih =>
    cases qs with
    | nil => simp [finish,scale,column,ih,mul_assoc]
    | cons q qs => exact ih qs (combined q a z)

/-- The prefix length is implicitly capped at the number of remaining pairs.
Rows beyond the suffix are zero. Restricting b to Fin (2^m) clips the output. -/
def output (s : Stage p r h) (gamma : K) (ys : List K) (k logical : ℕ)
    (zk : Bool) (z : Fin s.count → Vec p) (b : ℕ) :=
  (if zk then scale (ys.drop (logical-k)) else 1) *
  ∑ a : Fin s.count,
    let qs := (s.query a).xs.drop k
    dot (rows (qs.drop ys.length) (start gamma a.val) b) (column ys qs (z a))

theorem output_eq (s : Stage p r h) (gamma : K) (ys : List K) (k logical : ℕ)
    (zk : Bool) (z : Fin s.count → Vec p) (b : ℕ)
    (same : ∀ a, (s.query a).xs.length = logical)
    (mode : zk = true ∨ ys.length ≤ logical-k) :
    output s gamma ys k logical zk z b =
      ∑ a : Fin s.count, finish ys ((s.query a).xs.drop k) (start gamma a.val) b (z a) := by
  rw [output,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [scale_eq,List.length_drop,same]
  rcases mode with e|le
  · rw [ite_eq_left e]
  · simp [List.drop_eq_nil_of_le le,scale]

theorem plain_eq (s : Stage p r h) (gamma : K) (xs ys : List K) (logical : ℕ)
    (zk : Bool) (b : ℕ) (same : ∀ a, (s.query a).xs.length = logical)
    (mode : zk = true ∨ ys.length ≤ logical) (size : 2^xs.length = 4+p) :
    folds (xs++ys) (WhirJointWeights.compress (forms s) gamma) b =
      output s gamma ys 0 logical zk (fun _ => laneColumn xs) b := by
  rw [folds_append,funext (plain_fold s gamma xs size),output_eq _ _ _ _ _ _ _ _ same mode]
  rw [folds_sum ys (fun a : Fin s.count => fun j =>
    dot (rows (s.query a).xs (start gamma a.val) j) (laneColumn xs))]
  simp only [finish_eq,List.drop_zero]

theorem virtual_eq (s : Stage p r h) (gamma : K) (xs ys : List K) (logical : ℕ)
    (zk : Bool) (b : ℕ) (same : ∀ a, (s.query a).xs.length = logical)
    (t : Table) (built : newTable xs.length = .created t) (k : ℕ) (fit : k ≤ logical)
    (mode : zk = true ∨ ys.length ≤ logical-k) (size : 2^xs.length = 2^k*(4+p)) :
    folds (xs++ys) (weights (some (2^xs.length)) (WhirJointWeights.compress (forms s) gamma)) b =
      output s gamma ys k logical zk (fun a => right t xs k (s.query a)) b := by
  rw [fast_eq s gamma xs ys t built k size (fun i => by rw [same]; exact fit),
    output_eq _ _ _ _ _ _ _ _ same mode]
  rfl

/-- Expand a shared low prefix once after accumulating the high rows. -/
def expand : Pairs p → (ℕ → Vec p) → ℕ → Vec p
  | [],z => z
  | q::qs,z => fun i => row (expand qs z (i/2)) (q (decide (i%2 = 1)))

theorem expand_sum {ι : Type} [Fintype ι] (qs : Pairs p) (z : ι → ℕ → Vec p) (b : ℕ) (j : Lane p) :
    expand qs (fun b i => ∑ a, z a b i) b j = ∑ a, expand qs (z a) b j := by
  induction qs generalizing b j with
  | nil => rfl
  | cons q qs ih =>
    simp only [expand,row,ih,sum_mul]
    rw [sum_comm]

theorem expand_append (lo high : Pairs p) (u : Vec p) :
    expand lo (rows high u) = rows (lo++high) u := by
  induction lo with
  | nil => rfl
  | cons q qs ih =>
    funext i
    rw [expand,ih,List.cons_append,rows]

def flat (s : Stage p r h) (gamma : K) (lo : Pairs p) (i : ℕ) :=
  expand lo (fun b j => ∑ a : Fin s.count,
    rows ((s.query a).xs.drop lo.length) (start gamma a.val) b j)
    (i/(4+p)) ⟨i%(4+p),Nat.mod_lt _ (by omega)⟩

theorem flat_eq (s : Stage p r h) (gamma : K) (lo : Pairs p)
    (common : ∀ a, (s.query a).xs.take lo.length = lo) :
    flat s gamma lo = WhirJointWeights.compress (forms s) gamma := by
  funext i
  let j : Lane p := ⟨i%(4+p),Nat.mod_lt _ (by omega)⟩
  have addr : i/(4+p)*(4+p)+j.val = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have c := compressed s gamma (i/(4+p)) j
  rw [addr] at c
  rw [flat,c,expand_sum lo (fun a : Fin s.count =>
    rows ((s.query a).xs.drop lo.length) (start gamma a.val))]
  apply sum_congr rfl
  intro a _
  have same := List.take_append_drop lo.length (s.query a).xs
  rw [common] at same
  rw [expand_append,same]

def pack (n : ℕ) (w : ℕ → K) := List.ofFn (fun i : Fin n => w i.val)

def shrink (xs : List K) (a : K) :=
  pack (xs.length/2) (fun b => WhirNttBlocks.read xs (2*b) +
    a * (WhirNttBlocks.read xs (2*b+1)-WhirNttBlocks.read xs (2*b)))

theorem shrink_pack (n : ℕ) (w : ℕ → K) (a : K) :
    shrink (pack (2*n) w) a = pack n (fold w a) := by
  have len : (pack (2*n) w).length = 2*n := List.length_ofFn
  have get (i) (hi : i < 2*n) : WhirNttBlocks.read (pack (2*n) w) i = w i := by
    rw [WhirNttBlocks.read,List.getElem?_eq_getElem (by omega),Option.getD_some]
    simp only [pack,List.getElem_ofFn]
  rw [shrink,len,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  unfold pack
  congr 1
  funext i
  change WhirNttBlocks.read (pack (2*n) w) (2*i.val) + a *
    (WhirNttBlocks.read (pack (2*n) w) (2*i.val+1)-WhirNttBlocks.read (pack (2*n) w) (2*i.val)) = _
  rw [get _ (by omega),get _ (by omega)]
  rfl

theorem fallback (m : ℕ) (xs : List K) (w : ℕ → K) :
    xs.foldl shrink (pack (2^(m+xs.length)) w) = pack (2^m) (folds xs w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,← Nat.add_assoc,pow_succ',List.foldl_cons,shrink_pack,ih,folds]

abbrev Plan := Option (ℕ × Table)
def tag (plan : Plan) := plan.map (fun z => (2 : ℕ)^z.1)
def cut (laneVars : ℕ) (plan : Plan) := (plan.map Prod.fst).getD laneVars

def Valid (laneVars logical : ℕ) : Plan → Prop
  | none => True
  | some (n,t) => laneVars ≤ n ∧ n ≤ laneVars+logical ∧ newTable n = .created t

/-- On valid sizes the short branch materializes the shared-prefix weights.
The long branch constructs just the final cube. -/
def evaluate (s : Stage p r h) (gamma : K) (alphas : List K) (laneVars logical m : ℕ)
    (zk : Bool) (plan : Plan) (lo : Pairs p) : List K :=
  let n := cut laneVars plan
  if alphas.length < n then
    alphas.foldl shrink (pack (2^(m+alphas.length)) (weights (tag plan) (flat s gamma lo)))
  else
    let xs := alphas.take n
    let ys := alphas.drop n
    let k := n-laneVars
    let z := match plan with
      | none => fun _ : Fin s.count => laneColumn (p := p) xs
      | some (_,t) => fun a : Fin s.count => right t xs k (s.query a)
    pack (2^m) (output s gamma ys k logical zk z)

theorem evaluate_eq (s : Stage p r h) (gamma : K) (alphas : List K) (laneVars logical m : ℕ)
    (zk : Bool) (plan : Plan) (lo : Pairs p)
    (width : 2^laneVars = 4+p) (same : ∀ a, (s.query a).xs.length = logical)
    (mode : zk = true ∨ alphas.length ≤ laneVars+logical)
    (valid : Valid laneVars logical plan)
    (common : ∀ a, (s.query a).xs.take lo.length = lo) :
    evaluate s gamma alphas laneVars logical m zk plan lo =
      pack (2^m) (folds alphas (weights (tag plan) (WhirJointWeights.compress (forms s) gamma))) := by
  unfold evaluate
  dsimp only
  split
  · rw [flat_eq s gamma lo common,fallback]
  · rename_i enough
    congr 1
    funext b
    cases plan with
    | none =>
      have le : laneVars ≤ alphas.length := le_of_not_gt enough
      have len : (alphas.take laneVars).length = laneVars := by
        rw [List.length_take,min_eq_left le]
      have h := plain_eq s gamma (alphas.take laneVars) (alphas.drop laneVars) logical zk b
        same (mode.imp_right fun _ => by rw [List.length_drop]; omega) (by rw [len,width])
      rw [List.take_append_drop] at h
      simpa only [cut,Option.map_none,Option.getD_none,Nat.sub_self,tag,
        WhirVirtualNTT.direct,id_eq] using h.symm
    | some info =>
      obtain ⟨n,t⟩ := info
      obtain ⟨loN,hiN,built⟩ := valid
      have le : n ≤ alphas.length := le_of_not_gt enough
      have len : (alphas.take n).length = n := by rw [List.length_take,min_eq_left le]
      have size : 2^(alphas.take n).length = 2^(n-laneVars)*(4+p) := by
        rw [len,← width,← pow_add,Nat.sub_add_cancel loN]
      have h := virtual_eq s gamma (alphas.take n) (alphas.drop n) logical zk b same t
        (by rw [len]; exact built) (n-laneVars) (by omega) (mode.imp_right fun _ => by rw [List.length_drop]; omega) size
      rw [List.take_append_drop,len] at h
      exact h.symm

/-- The LiftWHIR verifier combines one clipped cube per stage in stage order. -/
def accumulate (m : ℕ) (beta : K) (cubes : Fin (h+1) → List K) :=
  pack (2^m) (fun b => ∑ i, beta^i.val * WhirNttBlocks.read (cubes i) b)

theorem accumulate_eq (m : ℕ) (beta : K) (alphas : List K)
    (w : WhirJointWeights.Forms h) (cubes : Fin (h+1) → List K)
    (computed : ∀ i, cubes i = pack (2^m) (folds alphas (w i))) :
    accumulate m beta cubes =
      pack (2^m) (folds alphas (WhirJointWeights.compress w beta)) := by
  unfold accumulate pack
  congr 1
  funext b
  have read (i : Fin (h+1)) : WhirNttBlocks.read (cubes i) b.val = folds alphas (w i) b.val := by
    rw [computed,WhirNttBlocks.read,List.getElem?_eq_getElem (by
      rw [pack,List.length_ofFn]; exact b.isLt),Option.getD_some]
    simp only [pack,List.getElem_ofFn]
  simp only [read,fold_eq,WhirJointWeights.compress,WhirAuxLinear.combine,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

open scoped Classical

def commonCount (xs ys : Pairs p) :=
  ((xs.zip ys).takeWhile fun ab => decide (ab.1 = ab.2)).length

theorem common_take (xs ys : Pairs p) (n : ℕ) (le : n ≤ commonCount xs ys) :
    ys.take n = xs.take n := by
  induction xs generalizing ys n with
  | nil =>
    simp [commonCount] at le
    simp [le]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp [commonCount] at le
      simp [le]
    | cons y ys =>
      cases n with
      | zero => rfl
      | succ n =>
        by_cases h : x = y
        · subst y
          simp [commonCount] at le
          rw [List.take_succ_cons,List.take_succ_cons,ih ys n le]
        · simp [commonCount,h] at le

def first (s : Stage p r h) : Fin s.count := ⟨0,by
  have hw := s.width
  by_contra e
  rw [Nat.eq_zero_of_not_pos e,zero_mul] at hw
  omega⟩

def sharedLen (s : Stage p r h) :=
  univ.inf' (show (univ : Finset (Fin s.count)).Nonempty from ⟨first s,mem_univ _⟩)
    (fun a => commonCount (s.query (first s)).xs (s.query a).xs)

def shared (s : Stage p r h) := (s.query (first s)).xs.take (sharedLen s)

theorem shared_eq (s : Stage p r h) (a : Fin s.count) :
    (s.query a).xs.take (shared s).length = shared s := by
  have bound : sharedLen s ≤ commonCount (s.query (first s)).xs (s.query a).xs :=
    inf'_le (fun j => commonCount (s.query (first s)).xs (s.query j).xs) (mem_univ a)
  have le : (shared s).length ≤ sharedLen s := by
    rw [shared,List.length_take]; exact min_le_left _ _
  rw [common_take _ _ _ (le.trans bound)]
  have e : (shared s).take (shared s).length = shared s := List.take_length
  unfold shared at le e
  rw [List.take_take,min_eq_left le] at e
  exact e

end
end FormalProof4FHE.HasteBoots.WhirFinalCube
