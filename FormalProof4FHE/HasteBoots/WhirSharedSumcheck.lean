module
public import FormalProof4FHE.HasteBoots.WhirAuxBatch

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSharedSumcheck
open WhirAuxLinear WhirPriorScalars WhirGamma WhirSharedMachine
open WhirGoldFour (K)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

def etaTag := utf8 "WHIR shared multi-root eta v1"
def alphaTag := utf8 "WHIR sumcheck alpha v1"

section
variable {F : Type} [Field F] {m : ℕ}

def dot (n : ℕ) (a w : ℕ → F) := ∑ i ∈ range n, a i * w i

def fold (a : ℕ → F) (x : F) (i : ℕ) := a (2*i) + x * (a (2*i+1) - a (2*i))

theorem pair (n : ℕ) (f : ℕ → F) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

/-- Coefficients of the product of the two adjacent-pair interpolants. -/
def honest (n : ℕ) (a w : ℕ → F) : Fin 3 → F :=
  let da := fun i => a (2*i+1) - a (2*i)
  let dw := fun i => w (2*i+1) - w (2*i)
  ![∑ i ∈ range n, a (2*i) * w (2*i),
    ∑ i ∈ range n, (a (2*i) * dw i + da i * w (2*i)),
    ∑ i ∈ range n, da i * dw i]

def horner (p : Fin 3 → F) (x : F) := p 0 + x * (p 1 + x * p 2)
def boolean (p : Fin 3 → F) := p 0 + p 0 + p 1 + p 2

theorem horner_eq (p : Fin 3 → F) (x : F) : horner p x = combine p x := by
  simp [combine,Fin.sum_univ_succ,horner]
  ring

theorem eval_fold (n : ℕ) (a w : ℕ → F) (x : F) :
    horner (honest n a w) x = dot n (fold a x) (fold w x) := by
  simp [horner,honest,dot,fold,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem endpoints (n : ℕ) (a w : ℕ → F) :
    boolean (honest n a w) = dot (2*n) a w := by
  have h (p : Fin 3 → F) : boolean p = horner p 0 + horner p 1 := by
    unfold boolean horner
    ring
  rw [h,eval_fold,eval_fold,dot,dot,dot,pair,← sum_add_distrib]
  simp [fold]

structure State (F : Type) where
  size : ℕ
  row : ℕ → F
  weight : ℕ → F
  sigma : F

def State.Correct (s : State F) := dot s.size s.row s.weight = s.sigma

def State.next (s : State F) (p : Fin 3 → F) (x : F) : State F :=
  ⟨s.size / 2,fold s.row x,fold s.weight x,horner p x⟩

def State.gap (s : State F) (p : Fin 3 → F) := honest (s.size/2) s.row s.weight - p

theorem difference (a b : Fin m → F) (x : F) : combine (a-b) x = combine a x - combine b x := by
  simp only [combine,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem backward (s : State F) (p : Fin 3 → F) (x : F) (even : 2 * (s.size/2) = s.size)
    (eq : boolean p = s.sigma) (clean : ¬ trap (s.gap p) x)
    (ok : (s.next p x).Correct) : s.Correct := by
  have h : combine (s.gap p) x = 0 := by
    rw [State.gap,difference,← horner_eq,← horner_eq,eval_fold,sub_eq_zero]
    exact ok
  have same : honest (s.size/2) s.row s.weight = p :=
    sub_eq_zero.mp (funext (recover _ _ clean h))
  rw [← same,endpoints,even] at eq
  exact eq

/-- Index m is the extension-field mask, with factor eta^m. -/
structure Batch (F : Type) (m : ℕ) where
  size : ℕ
  rows : Fin (m+1) → ℕ → F
  weight : ℕ → F
  claims : Fin (m+1) → F

def Batch.start (b : Batch F m) (eta : F) : State F :=
  ⟨b.size,fun j => combine (fun i => b.rows i j) eta,b.weight,combine b.claims eta⟩

def Batch.gaps (b : Batch F m) := (fun i => dot b.size (b.rows i) b.weight) - b.claims

theorem unbatch (b : Batch F m) (eta : F) (clean : ¬ trap b.gaps eta)
    (ok : (b.start eta).Correct) : ∀ i, dot b.size (b.rows i) b.weight = b.claims i := by
  have h : combine b.gaps eta = 0 := by
    rw [Batch.gaps,difference,sub_eq_zero]
    refine Eq.trans ?_ ok
    simp only [Batch.start,combine,dot,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  exact fun i => sub_eq_zero.mp (recover _ _ clean h i)

end

variable {r m : ℕ} (profile : Digest) (plan : Fin r → Request)
    (state : Input → View r → State K) (msg : Input → Fin 3 → K)

/-- A trace may stop after any number of adjacent-pair folds. The
prefix before each draw includes the serialized sumcheck message. -/
def Trace (u : World) (log : List Observation) :
    List K → Input → State K → Input → State K → Prop
  | [], pre, s, last, t => pre = last ∧ s = t
  | x :: xs, pre, s, last, t => ∃ (bytes post : Input) (v : View r),
    let key := pre ++ bytes
    Ready profile key plan u v ∧ state key v = s ∧
    2 * (s.size/2) = s.size ∧ boolean (msg key) = s.sigma ∧
    completed profile alphaTag key post x (shared u) log ∧
    Trace u log xs post (s.next (msg key) x) last t

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

def polyBad (key : Input) (v : View r) := trap ((state key v).gap (msg key))

theorem rounds :
    ∃ exc : Set World, law exc ≤ rate q 2 ∧
    ∀ u ∉ exc, ∀ xs pre s last t,
      Trace profile plan state msg u (history step q start u).2 xs pre s last t →
      t.Correct → s.Correct := by
  obtain ⟨exc,sz,clean⟩ := charge profile step start q alphaTag plan (polyBad state msg) 2
    (fun _ _ => WhirAuxLinear.count _)
  refine ⟨exc,sz,?_⟩
  intro u out xs
  induction xs with
  | nil =>
    intro pre s last t run
    rw [Trace] at run
    rw [run.2]
    exact id
  | cons x xs ih =>
    intro pre s last t run ok
    rw [Trace] at run
    obtain ⟨bytes,post,v,ready,same,even,eq,done,rest⟩ := run
    have h := clean u out _ _ _ done v ready
    unfold polyBad at h
    rw [same] at h
    exact backward _ _ x even eq h (ih _ _ _ _ rest ok)

variable (batch : Input → View r → Batch K m)

def etaBad (pre : Input) (v : View r) := trap (batch pre v).gaps

def cost (m q : ℕ) := rate q m + rate q 2

/-- A single charge for all alpha queries in the entire log, including
queries before the verifier starts. The last folded target can be
discharged by a separate proof of the remaining WHIR rounds. -/
theorem sound :
    ∃ exc : Set World, law exc ≤ cost m q ∧
    ∀ u ∉ exc, ∀ pre post eta v xs last t,
      Ready profile pre plan u v →
      completed profile etaTag pre post eta (shared u) (history step q start u).2 →
      Trace profile plan state msg u (history step q start u).2 xs post
        ((batch pre v).start eta) last t →
      t.Correct →
      ∀ i, dot (batch pre v).size ((batch pre v).rows i) (batch pre v).weight =
        (batch pre v).claims i := by
  obtain ⟨e1,b1,h1⟩ := charge profile step start q etaTag plan (etaBad batch) m
    (fun _ _ => WhirAuxLinear.count _)
  obtain ⟨e2,b2,h2⟩ := rounds profile plan state msg step start q
  refine ⟨e1 ∪ e2,(measure_union_le _ _).trans (add_le_add b1 b2),?_⟩
  intro u out pre post eta v xs last t ready done run ok
  exact unbatch _ _ (h1 u (fun h => out (Or.inl h)) pre post eta done v ready)
    (h2 u (fun h => out (Or.inr h)) xs post _ last t run ok)


open NativeFields (Goldilocks)

/-- The fifth row and its claimed evaluation are unrestricted. The
verifier appends them before eta just like the four ordinary roots. -/
def Linked (b : Batch K 4) (x : Cross) (beta : K) :=
  ∃ (rows : Fin 4 → Fin b.size → Goldilocks) (weights : Fin 4 → Fin b.size → K),
    (∀ u s, x.actual u s = ∑ j, rows u j • weights s j) ∧
    (∀ u (j : Fin b.size), b.rows (Fin.castSucc u) j.val = algebraMap Goldilocks K (rows u j)) ∧
    (∀ j : Fin b.size, b.weight j.val = combine (fun s => weights s j) beta) ∧
    ∀ u, b.claims (Fin.castSucc u) = combine (x.sent u) beta

theorem link {b : Batch K 4} {x : Cross} {beta : K} (binding : Linked b x beta)
    (ok : ∀ i, dot b.size (b.rows i) b.weight = b.claims i) : WhirAuxBatch.Opened x beta := by
  obtain ⟨rows,weights,entries,row,weight,claim⟩ := binding
  refine ⟨b.size,rows,weights,entries,?_⟩
  intro u
  rw [← claim,← ok,dot,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [row,weight,Algebra.smul_def]

variable (roots : Input → View r → Batch K 4)

def gammaTag := utf8 "WHIR shift gamma v1"

/-- The OOD evaluation is first. Sampled positions follow in draw order,
including repeated indices. The row can be selected afresh at each root. -/
structure Shift where
  vars : ℕ
  count : ℕ
  point : Fin count → K
  value : Fin count → K
  base : State K

def Shift.weights (c : Shift) (i : Fin c.count) := WhirBooleanRows.table (c.point i) c.vars

def Shift.next (c : Shift) (g : K) : State K :=
  ⟨c.base.size,c.base.row,fun j => c.base.weight j +
     ∑ i : Fin c.count, g^(i.val+1) * c.weights i j,
    c.base.sigma + ∑ i : Fin c.count, g^(i.val+1) * c.value i⟩

def Shift.gaps (c : Shift) : Fin (c.count+1) → K :=
  Fin.cons (dot c.base.size c.base.row c.base.weight - c.base.sigma)
    (fun i => dot c.base.size c.base.row (c.weights i) - c.value i)

theorem shift_eq (c : Shift) (g : K) :
    combine c.gaps g = dot c.base.size c.base.row (c.next g).weight - (c.next g).sigma := by
  rw [Shift.gaps,WhirAuxLinear.head]
  simp only [Shift.next,dot,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,mul_sum]
  have h : (∑ i : Fin c.count, ∑ j ∈ range c.base.size,
      g^(i.val+1) * (c.base.row j * c.weights i j)) =
      ∑ j ∈ range c.base.size, ∑ i : Fin c.count, c.base.row j * (g^(i.val+1) * c.weights i j) := by
    rw [sum_comm]
    simp only [mul_left_comm]
  rw [h]
  abel

def Shift.Points (c : Shift) :=
  ∀ i, dot c.base.size c.base.row (c.weights i) = c.value i

theorem shift_back (c : Shift) (g : K) (clean : ¬ trap c.gaps g) (ok : (c.next g).Correct) :
    c.base.Correct ∧ c.Points := by
  have eq := recover _ _ clean ((shift_eq c g).trans (sub_eq_zero.mpr ok))
  constructor
  · exact sub_eq_zero.mp (eq 0)
  · intro i
    have h := eq i.succ
    rw [Shift.gaps,Fin.cons_succ] at h
    exact sub_eq_zero.mp h

variable (limit : ℕ) (shift : Input → View r → Shift)

def shiftBad (pre : Input) (v : View r) (z : K) :=
  (shift pre v).count ≤ limit ∧ trap (shift pre v).gaps z

theorem shifts :
    ∃ exc : Set World, law exc ≤ rate q limit ∧
    ∀ u ∉ exc, ∀ pre post g v,
      Ready profile pre plan u v →
      completed profile gammaTag pre post g (shared u) (history step q start u).2 →
      let c := shift pre v
      c.count ≤ limit → (c.next g).Correct → c.base.Correct ∧ c.Points := by
  have small (pre : Input) (v : View r) : (univ.filter (shiftBad limit shift pre v)).card ≤ limit := by
    by_cases h : (shift pre v).count ≤ limit
    · unfold shiftBad; simp only [h,true_and]
      exact (WhirAuxLinear.count _).trans h
    · unfold shiftBad; simp [h]
  obtain ⟨exc,sz,clean⟩ := charge profile step start q gammaTag plan _ limit small
  refine ⟨exc,sz,?_⟩
  intro u out pre post g v ready done c le
  exact shift_back c g (fun h => clean u out pre post g done v ready ⟨le,h⟩)


/-- The remaining consistency obligation between committed words only
needs to hold once all the shift point equations have been recovered. -/
def Bridge (t : State K) (c : Shift) :=
  c.base.size = 2^c.vars ∧ c.base.size = t.size ∧ c.base.sigma = t.sigma ∧
  (∀ i < t.size, c.base.weight i = t.weight i) ∧
  (c.Points → ∀ i < t.size, c.base.row i = t.row i)

theorem bridge_back {t : State K} {c : Shift} (h : Bridge t c)
    (ok : c.base.Correct ∧ c.Points) : t.Correct := by
  obtain ⟨_,sz,hs,hw,agree⟩ := h
  have ht := ok.1
  unfold State.Correct dot at ht ⊢
  rw [sz,hs] at ht
  exact (sum_congr rfl (fun i hi => by rw [agree ok.2 i (mem_range.mp hi),hw i (mem_range.mp hi)])).symm.trans ht

variable (finalRow : Input → ℕ → K)

def Final (f : ℕ → K) (s : State K) := (∀ i < s.size, f i = s.row i) ∧ dot s.size f s.weight = s.sigma

theorem final_back {s : State K} {f : ℕ → K} (h : Final f s) : s.Correct := by
  obtain ⟨agree,eq⟩ := h
  unfold State.Correct dot
  exact (sum_congr rfl (fun i hi => by rw [agree i (mem_range.mp hi)])).symm.trans eq

/-- One block of alpha folds before each shift and one final block. -/
def Path (u : World) (log : List Observation) : ℕ → Input → State K → Prop
  | 0, pre, s => ∃ xs last t bytes, Trace profile plan state msg u log xs pre s last t ∧ Final (finalRow (last ++ bytes)) t
  | n+1, pre, s => ∃ xs last t bytes post g v,
      let key := last ++ bytes
      let c := shift key v
      Trace profile plan state msg u log xs pre s last t ∧
      Ready profile key plan u v ∧ c.count ≤ limit ∧ Bridge t c ∧
      completed profile gammaTag key post g (shared u) log ∧
      Path u log n post (c.next g)

def pathCost (limit q : ℕ) := rate q 2 + rate q limit

theorem path_sound :
    ∃ exc : Set World, law exc ≤ pathCost limit q ∧
    ∀ u ∉ exc, ∀ n pre s, Path profile plan state msg limit shift finalRow u
      (history step q start u).2 n pre s → s.Correct := by
  obtain ⟨e1,b1,h1⟩ := rounds profile plan state msg step start q
  obtain ⟨e2,b2,h2⟩ := shifts profile plan step start q limit shift
  refine ⟨e1 ∪ e2,(measure_union_le _ _).trans (add_le_add b1 b2),?_⟩
  intro u out n
  have alpha := h1 u (fun h => out (Or.inl h))
  have gamma := h2 u (fun h => out (Or.inr h))
  induction n with
  | zero =>
    intro pre s run
    rw [Path] at run
    obtain ⟨xs,last,t,bytes,block,h⟩ := run
    exact alpha xs pre s last t block (final_back h)
  | succ n ih =>
    intro pre s run
    rw [Path] at run
    obtain ⟨xs,last,t,bytes,post,g,v,block,ready,le,bridge,done,rest⟩ := run
    exact alpha xs pre s last t block (bridge_back bridge
      (gamma _ post g v ready done le (ih _ _ rest)))

def Receipt (u : World) (x : Cross) (beta : K) :=
  ∃ pre post eta v n,
    Ready profile pre plan u v ∧
    completed profile etaTag pre post eta (shared u) (history step q start u).2 ∧
    Path profile plan state msg limit shift finalRow u (history step q start u).2 n post
      ((roots pre v).start eta) ∧ Linked (roots pre v) x beta

def allowance (limit q : ℕ) := rate q 4 + pathCost limit q

theorem openings :
    ∃ exc : Set World, law exc ≤ allowance limit q ∧
    ∀ u ∉ exc, ∀ x beta,
      Receipt profile plan state msg step start q roots limit shift finalRow u x beta →
      WhirAuxBatch.Opened x beta := by
  obtain ⟨e1,b1,h1⟩ := charge profile step start q etaTag plan (etaBad roots) 4
    (fun _ _ => WhirAuxLinear.count _)
  obtain ⟨e2,b2,h2⟩ := path_sound profile plan state msg step start q limit shift finalRow
  refine ⟨e1 ∪ e2,(measure_union_le _ _).trans (add_le_add b1 b2),?_⟩
  rintro u out x beta ⟨pre,post,eta,v,n,ready,done,run,binding⟩
  exact link binding (unbatch _ eta (h1 u (fun h => out (Or.inl h)) pre post eta done v ready)
    (h2 u (fun h => out (Or.inr h)) n post _ run))

open WhirOtp WhirLiftBatch WhirClassicalRounds WhirRowSearch WhirAgreement
variable {a n : ℕ} (L B : ℕ) (earlier : Fin a → Request)
    (book : Input → View a → Ledger n)
    (terminal : Input → K → View a → Terminal)
    (cross : Input → K → K → View a → Cross)

/-- Use the shared WHIR transcript to discharge the four auxiliary
openings in the masked lift theorem, with one joint exceptional set. -/
theorem combined (maxPoints : ℕ) (shiftsAt : Input → View r → Shift) {s b d j : ℕ} {agr : ℚ} (liftProfile : Digest) (liftL : ℕ)
    (c : Certificate (2^b) (2^d+j) agr) (bits : b ≤ 20)
    (limit : c.B ≤ 21) (ok : WhirOrdinary.Checked c)
    (root : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : root^(2^(b+shift-1)) = -1)
    (m : ℕ) (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^b)) (rows : Input → ℕ → Row (2^b))
    (mem : Input → Memory) (off : Input → ℕ) (beta : Input → K)
    (terms : Input → ℕ → Fin s → Terms) :
    let xs := WhirDomain.points b root shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^183) + WhirAuxBatch.cost n q + allowance maxPoints q ∧
      ∀ u ∉ exc, ∀ (pre last suffix post final : Input) (t : Fin m → K) (g h otp : K),
        pre.length = liftL →
        chain liftProfile multiLabel (shared u) (history step q start u).2 last m pre t →
        completed liftProfile firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
        completed liftProfile secondTag post final h (shared u) (history step q start u).2 →
        let v := fun i : Fin m => rows pre i.val
        let good := valid d (2^d+j) c.A xs (w pre) (alpha pre)
        (¬ good (unblind (init pre) (pad (mem pre) (off pre))) ∨ ∃ i, ¬ good (unblind (v i) (rowPad (mem pre) (beta pre) (terms pre) i.val))) →
        WhirAuxBatch.Clears profile step start q L B earlier book terminal cross u (mem pre)
          (wire (off pre) (beta pre) (terms pre) t) otp
          (Receipt profile plan state msg step start q roots maxPoints shiftsAt finalRow u) →
          ¬ inner d j c.A xs (w pre) (alpha pre) (unblind (init pre + mix v t) otp) g h := by
  intro xs
  obtain ⟨e1,b1,h1⟩ := WhirAuxBatch.combined profile step start q L B earlier book terminal cross
    liftProfile liftL c bits limit ok root shift pos half m w alpha init rows mem off beta terms
  obtain ⟨e2,b2,h2⟩ := openings profile plan state msg step start q roots maxPoints shiftsAt finalRow
  refine ⟨e1 ∪ e2,(measure_union_le _ _).trans (add_le_add b1 b2),?_⟩
  intro u out pre last suffix post final t g h otp len runs d1 d2 v good bad receipt
  apply h1 u (fun h => out (Or.inl h)) pre last suffix post final t g h otp len runs d1 d2 bad
  obtain ⟨a,p,gap,p',suf,p'',z,y,k,w,la,lb,da,db,dc,ready,nz,bound,check,rest⟩ := receipt
  exact ⟨a,p,gap,p',suf,p'',z,y,k,w,la,lb,da,db,dc,ready,nz,bound,
    h2 u (fun h => out (Or.inr h)) _ _ check,rest⟩


section
open WhirBooleanRows (table left right)
variable {F : Type} [Field F]

def eqTerm (z x : F) := (1-z)*(1-x)+z*x

theorem fold_table (d : ℕ) (z x : F) (i : ℕ) (lt : i < 2^d) :
    fold (table z (d+1)) x i = eqTerm z x * table (z*z) d i := by
  induction d generalizing i with
  | zero =>
    have : i = 0 := by simpa using lt
    subst i
    simp [fold,table,WhirBooleanRows.join,eqTerm]
    ring
  | succ d ih =>
    have power : z^(2^(d+1)) = (z*z)^(2^d) := by
      rw [← sq,← pow_mul,pow_succ']
    rw [pow_succ] at lt
    by_cases low : i < 2^d
    · have a : 2*i < 2^(d+1) := by rw [pow_succ]; omega
      have b : 2*i+1 < 2^(d+1) := by rw [pow_succ]; omega
      have h := ih i low
      unfold fold at h ⊢
      rw [table,left a,left b,WhirBooleanRows.table.eq_2 (z*z),left low,← mul_assoc,← h,power]
      ring
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
      have h := ih j (by omega)
      unfold fold at h ⊢
      rw [show 2*(2^d+j)+1 = 2^(d+1)+(2*j+1) by rw [pow_succ]; omega,
        show 2*(2^d+j) = 2^(d+1)+2*j by rw [pow_succ]; omega,
        table,right,right,WhirBooleanRows.table.eq_2 (z*z),right,← mul_assoc,← h,power]
      ring

def folds : List F → (ℕ → F) → ℕ → F
  | [], w => w
  | x :: xs, w => folds xs (fold w x)

def update : List F → F → F → ℕ → ℕ → F
  | [], z, scale, d, i => scale * table z d i
  | x :: xs, z, scale, d, i => update xs (z*z) (scale * eqTerm z x) d i

/-- Propagate a shift through the suffix of alphas at its own offset,
as done by the final weight reconstruction loop. -/
theorem suffix (xs : List F) (d : ℕ) (w : ℕ → F) (z scale : F) (i : ℕ) (lt : i < 2^d) :
    folds xs (fun j => w j + scale * table z (d + xs.length) j) i =
      folds xs w i + update xs z scale d i := by
  have congruent (ys : List F) (u v : ℕ → F)
      (h : ∀ j < 2^(d+ys.length), u j = v j) : folds ys u i = folds ys v i := by
    induction ys generalizing u v with
    | nil => exact h i (by simpa using lt)
    | cons x ys ih =>
      apply ih
      intro j hj
      rw [List.length_cons,← Nat.add_assoc,pow_succ] at h
      unfold fold
      rw [h _ (by omega),h _ (by omega)]
  induction xs generalizing w z scale with
  | nil => rfl
  | cons x xs ih =>
    rw [folds,folds,update,← ih,List.length_cons,← Nat.add_assoc]
    apply congruent
    intro j hj
    have h := fold_table _ z x j hj
    unfold fold at h ⊢
    rw [mul_assoc scale,← h]
    ring

end

open WhirParameters (goldExt4Size round7Aux4M15C128Schedule)

theorem schedule :
    ∀ t ∈ round7Aux4M15C128Schedule.queries, t + 1 ≤ 107 := by
  simp [round7Aux4M15C128Schedule]

theorem numeric : allowance 107 q ≤ (q : ENNReal) * (1 / 2^249) := by
  have nz : 0 < goldExt4Size := by decide +kernel
  unfold allowance pathCost rate
  rw [← mul_add,← mul_add,← ENNReal.add_div,← ENNReal.add_div]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^249 : ENNReal),← mul_div_assoc,mul_one]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact_mod_cast (show (4+(2+107))*2^249 ≤ goldExt4Size by decide +kernel)

end
end FormalProof4FHE.HasteBoots.WhirSharedSumcheck
