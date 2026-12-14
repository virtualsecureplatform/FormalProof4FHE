module
public import FormalProof4FHE.HasteBoots.WhirLiftFreeze

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirJointBatch
open WhirGoldFour (K)
open WhirBooleanRows WhirRowClaims WhirSharedMachine WhirClassicalRounds
open WhirGamma WhirAgreement WhirParameters WhirRowSearch
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open WhirLiftBatch (Row allowance inner)
open WhirPulled (lift)
open InputIndexedOracle MeasureTheory Polynomial Finset
open scoped Classical
noncomputable section
variable {d b j n m k : ℕ} {agr : ℚ}

theorem descend (xs y : Fin n → Goldilocks) (distinct : Function.Injective (lift ∘ xs))
    (p : K[X]) (hp : p.natDegree < k)
    (large : k ≤ (matchesAt (lift ∘ xs) (lift ∘ y) p).card) :
    ∃ q : Goldilocks[X], p = q.map lift := by
  obtain ⟨s,sub,card⟩ := exists_subset_card_eq large
  have inj : Function.Injective xs := fun _ _ e => distinct (congrArg lift e)
  let q := Lagrange.interpolate s xs y
  have deg : q.natDegree < k := by
    by_cases z : q = 0
    · rw [z,natDegree_zero]; omega
    apply (natDegree_lt_iff_degree_lt z).mpr
    rw [← card]
    exact Lagrange.degree_interpolate_lt y inj.injOn
  refine ⟨q,?_⟩
  by_contra ne
  have agree (i) (hi : i ∈ s) : (q.map lift).eval ((lift ∘ xs) i) = (lift ∘ y) i := by
    simp only [Function.comp_apply,eval_map,eval₂_at_apply]
    exact congrArg lift (Lagrange.eval_interpolate_at_node y inj.injOn hi)
  have h := WhirCounting.intersection _ (lift ∘ y) distinct ne hp ((natDegree_map_le (f := lift)).trans_lt deg)
    s s (fun i hi => (mem_filter.mp (sub hi)).2) agree
  rw [inter_self,card] at h
  omega

theorem decode_lift (d : ℕ) (c : ℕ → Goldilocks) (i : ℕ) :
    decode d (lift ∘ c) i = lift (decode d c i) := by
  induction d generalizing c i with
  | zero => rfl
  | succ d ih =>
    simp only [decode,WhirBooleanRows.join,Pi.add_apply]
    split
    · exact ih _ _
    · rw [map_add,← ih,← ih]
      rfl

def tail (d : ℕ) (p : K[X]) := p /ₘ X^(2^d)

theorem degree (p : K[X]) (hp : p.natDegree < 2^d+j) :
    (tail d p).natDegree < j ∨ tail d p = 0 := by
  by_cases h : j = 0
  · right
    exact (divByMonic_eq_zero_iff (monic_X_pow _)).mpr (by
      rw [degree_X_pow]
      exact (degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < 2^d by omega))))
  left
  rw [tail,natDegree_divByMonic _ (monic_X_pow _),natDegree_X_pow]
  omega

theorem recover (d : ℕ) (p : K[X]) (v : ℕ → K)
    (rep : WhirOodBinding.represents d p v) (x : K) :
    WhirCosetEvaluation.value d v x + x^(2^d) * (tail d p).eval x = p.eval x := by
  let a := p %ₘ X^(2^d)
  have eq : WhirMaskedTail.restore d a (tail d p) = p := modByMonic_add_div _ _
  have deg : a.natDegree < 2^d := by
    have ne : (X : K[X])^(2^d) ≠ 1 := by
      intro h
      have bad := congrArg natDegree h
      rw [natDegree_X_pow,natDegree_one] at bad
      exact (by positivity : 0 < 2^d).ne' bad
    simpa only [natDegree_X_pow] using natDegree_modByMonic_lt p (monic_X_pow _) ne
  have ha : WhirOodBinding.represents d a v := by
    intro i hi
    rw [← rep i hi]
    exact decode_congr d (fun l hl => by
      conv_rhs => rw [← eq]
      exact (WhirMaskedTail.low _ _ _ l hl).symm) i hi
  rw [WhirOodBinding.value_eq deg ha,← WhirMaskedTail.value,eq]

def Joint (d j A : ℕ) (xs : Word n) (w : ℕ → K) (alpha : Fin 2 → K)
    (init : Row n) (v : Fin m → Row n) :=
  ∃ s : Finset (Fin n), A ≤ s.card ∧ ∀ y : Row n, y = init ∨ (∃ i, y = v i) →
    ∃ p : K[X], p.natDegree < 2^d+j ∧ measurements (weight d w) alpha p = y.2 ∧
      ∀ l ∈ s, p.eval (xs l) = y.1 l

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (profile : Digest) (L q : ℕ)

def Sound (d j b A : ℕ) (xs : Word (2^b)) (m : ℕ)
    (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^b)) (rows : Input → ℕ → Row (2^b)) :=
  ∃ exc : Set World, law exc ≤ allowance b q ∧
    ∀ u ∉ exc, ∀ (pre last suffix post final : Input) (t : Fin m → K) (g h : K),
      pre.length = L →
      chain profile multiLabel (shared u) (history step q start u).2 last m pre t →
      completed profile firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
      completed profile secondTag post final h (shared u) (history step q start u).2 →
      let v := fun i : Fin m => rows pre i.val
      inner d j A xs (w pre) (alpha pre) (init pre + mix v t) g h →
        Joint d j A xs (w pre) (alpha pre) (init pre) v

theorem sound (c : Certificate (2^b) (2^d+j) agr) (bits : b ≤ 20)
    (limit : c.B ≤ 21) (ok : WhirOrdinary.Checked c)
    (root : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : root^(2^(b+shift-1)) = -1)
    (m : ℕ) (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^b)) (rows : Input → ℕ → Row (2^b)) :
    Sound step start profile L q d j b c.A (WhirDomain.points b root shift) m w alpha init rows := by
  let xs := WhirDomain.points b root shift
  have dist : Function.Injective xs := WhirDomain.checked (by omega) pos half
  let list := fun (_ : Input) (v : Row (2^b)) =>
    WhirCandidateLedger.fromCertificate (a := b) (β := 0) c limit bits xs v.1 dist
  let base := fun (key : Input) (v : Row (2^b)) (p : K[X]) =>
    weight d (w (key.take L)) p - v.2.1
  let deepGap := fun (i : Fin 2) (key : Input) (v : Row (2^b)) (p : K[X]) =>
    p.eval (alpha (key.take L) i) - v.2.2 i
  obtain ⟨ex1,s1,ok1⟩ := WhirRowClaims.correlated step start profile multiLabel L q
    c (by omega) ok root shift pos half (fun pre => measurements (weight d (w pre)) (alpha pre)) init rows
  obtain ⟨ex2,s2,ok2⟩ := WhirGamma.two step start profile q multiLabel L m rows init
    list base (deepGap 0) (deepGap 1)
  refine ⟨ex1 ∪ ex2,(measure_union_le _ _).trans (add_le_add s1 s2),?_⟩
  intro u out pre last suffix post final t g h len runs d1 d2 v
  rintro ⟨p,tail,dp,dt,hit,sigma⟩
  let y := init pre + mix v t
  let P := WhirMaskedTail.restore d p tail
  have deg : P.natDegree < 2^d+j := WhirMaskedTail.degree p tail dp dt
  rw [WhirMaskedTail.positions] at hit
  have size : c.A ≤ (matchesAt xs y.1 P).card := hit
  have listed : (list (last ++ suffix) y).accepts P :=
    ⟨deg,_,size,fun _ hi => (mem_filter.mp hi).2⟩
  have old := (folded_eq profile multiLabel L m rows init len runs suffix).1
  have gap : base (last ++ suffix) y P + g*deepGap 0 (last ++ suffix) y P +
      h*deepGap 1 (last ++ suffix) y P = 0 := by
    simp only [base,deepGap,old]
    exact (WhirMaskedTail.sigma p tail dp _ _ _ _ _ _ _ _).mp sigma
  have together := ok2 u (fun x => out (Or.inr x)) pre last suffix post final t g h len runs d1 d2 P listed gap
  simp only [base,deepGap,old,sub_eq_zero] at together
  have certified : measurements (weight d (w pre)) (alpha pre) P = y.2 := by
    rw [measures]
    refine ⟨together.1,?_⟩
    intro i
    fin_cases i
    · exact together.2.1
    · exact together.2.2
  obtain ⟨a,r,da,ha,hr,_,same⟩ := ok1 u (fun x => out (Or.inl x)) m pre t len
    (draws_of_chain profile multiLabel m runs) P deg size certified
  refine ⟨_,size,?_⟩
  rintro row (rfl | ⟨i,rfl⟩)
  · exact ⟨a,da,ha,fun l hl => ((same l).mp hl).1⟩
  · exact ⟨r i,(hr i).1,(hr i).2,fun l hl => ((same l).mp hl).2 i⟩

open WhirLiftCache (Groups words blockAt)
open WhirJointList (Domain Agrees)
open WhirJointSource (Values up)
variable {g r f : ℕ}

def native (G : Groups g r) (b f : ℕ) (old : WhirMultiProof.Cache) (i : Fin r)
    (l : Fin (2^(b+f))) :=
  let row := G.row i
  let loc := (WhirFoldTransfer.layout b f).symm l
  WhirMultiProof.baseValue (blockAt (G.group row.1) b f old loc.1 row.2 loc.2)

def Measured (d : ℕ) (w : ℕ → K) (alpha : Fin 2 → K) (y : Fin r → Row n)
    (v : Values r) (z : WhirJointList.Bundle r) :=
  ∀ i, dot d (up v i) w = (y i).2.1 ∧ ∀ l,
    WhirCosetEvaluation.value d (up v i) (alpha l) + (alpha l)^(2^d) * (z i).eval (alpha l)
      = (y i).2.2 l

theorem extract (code : Domain b f (2^d+j)) (G : Groups g r) (old : WhirMultiProof.Cache)
    (base : ∀ l, ∃ x, code.xs l = lift x)
    {w : ℕ → K} {alpha : Fin 2 → K} {init : Row (2^(b+f))} {v : Fin m → Row (2^(b+f))}
    (joint : Joint d j code.cert.A code.xs w alpha init v)
    (y : Fin r → Row (2^(b+f))) (mem : ∀ i, y i = init ∨ ∃ a, y i = v a)
    (link : ∀ i, (y i).1 = words G b f old i) :
    ∃ u : Values r, ∃ z : WhirJointList.Bundle r,
      (∀ i, (z i).natDegree < j ∨ z i = 0) ∧
      Agrees code (words G b f old) (up u) z ∧ Measured d w alpha y u z := by
  obtain ⟨s,large,each⟩ := joint
  choose xs eq using base
  have ex : code.xs = lift ∘ xs := funext eq
  choose p dp hp ev using fun i => each (y i) (mem i)
  have basePoly (i : Fin r) : ∃ a : Goldilocks[X], p i = a.map lift := by
    apply descend xs (native G b f old i) (ex ▸ code.distinct) _ (dp i)
    refine (WhirClassicalRounds.numeric code.cert).1.1.trans (large.trans (card_le_card ?_))
    intro l hl
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [← ex,ev i l hl,link]
    rfl
  choose a ha using basePoly
  let u : Values r := fun i => decode d (a i).coeff
  have rep (i) : (decode d (p i).coeff) = up u i := by
    have coeffs : (p i).coeff = lift ∘ (a i).coeff := by
      funext l
      rw [ha,coeff_map]
      rfl
    funext l
    rw [coeffs,decode_lift]
    rfl
  have val (i) := recover d (p i) (up u i) (fun l _ => congrFun (rep i) l)
  refine ⟨u,fun i => tail d (p i),fun i => degree _ (dp i),large.trans (card_le_card ?_),?_⟩
  · intro l hl
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    rw [val,ev i l hl,link]
  · intro i
    have h := (measures _ _ _ _).mp (hp i)
    refine ⟨?_,fun l => (val i _).trans (h.2 l)⟩
    rw [← rep]
    exact h.1

open NativeNTTRoots (goldilocksTop goldilocksTop_half)

def main : Domain 19 1 (2^18 + 228) where
  agr := LiftWhirAndGkr.round7AgreementUpper 2
  cert := main14 (0 : Fin 4)
  limit := by decide +kernel
  small := (WhirOrdinary.all_checked.2.1 (0 : Fin 4)).1
  pos := by decide
  xs := WhirDomain.domain 20
  distinct := WhirDomain.domain_injective (by decide)

theorem main_sound (m : ℕ) (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^20)) (rows : Input → ℕ → Row (2^20)) :
    Sound step start profile L q 18 228 20 main.cert.A main.xs m w alpha init rows :=
  sound step start profile L q (d := 18) (j := 228) (b := 20) (main14 (0 : Fin 4))
    (by decide) main.limit (WhirOrdinary.all_checked.2.1 (0 : Fin 4))
    goldilocksTop 12 (by decide) goldilocksTop_half m w alpha init rows

open WhirGkrBooks (Located schema Schema)
open WhirJointSource (Layout Placement Fits physical)
open WhirLiftPhysical (tables folded)
open WhirLiftSource (Rep entry)
open WhirPulled (clear)
open WhirGkrTree (Identity)
open WhirDeltaParent (Parent)
open WhirMerkleCache (cache)

variable {s : WhirLookupRegistration.Setup} {index l : ℕ}
    {c : WhirGkrLayout.Chain s n l} {data : WhirGkrTerminal.Data s}
    {z : WhirLiftSource.Lift c data} {a aux : WhirOtp.Memory}
    {comm : WhirCacheAgreement.Commitments} {u : World}
    {step start q profile}

def source (desc : Parent → Schema s) (layout : Parent → Layout s r 18)
    (groups : Parent → Groups g r) : WhirLiftFreeze.Source s g r 18 228 19 1 :=
  ⟨main,desc,layout,groups⟩

theorem reduce (desc : Parent → Schema s) (layout : Parent → Layout s r 18)
    (groups : Parent → Groups g r)
    (result : WhirLiftFreeze.Result (source desc layout groups)
      profile step start q index u comm c data z a aux) :
    ∃ p first post, Located profile step start q index u comm c p first post ∧
      ∀ pos : Placement c data z r 18, desc p = schema data → Fits c data z pos (layout p) →
      ∀ (w : ℕ → K) (alpha : Fin 2 → K) (init : Row (2^20)) (v : Fin m → Row (2^20)),
      Joint 18 228 main.cert.A main.xs w alpha init v →
      ∀ y : Fin r → Row (2^20), (∀ i, y i = init ∨ ∃ e, y i = v e) →
      (∀ i, (y i).1 = words (groups p) 19 1 (cache step start q u) i) →
      ∃ vals tails, Measured 18 w alpha y vals tails ∧
        (¬ Identity c data (tables c data z (physical c data z pos vals)) a aux →
        ∃ i : Rep data, ∃ j : Fin (z.count i), ∃ lane,
          folded c data z (physical c data z pos vals) i j lane ≠ clear (entry (z.rows i) j) a lane) := by
  obtain ⟨p,fst,post,loc,good⟩ := result
  refine ⟨p,fst,post,loc,?_⟩
  intro pos hs hl w alpha init v joint y mem link
  obtain ⟨vals,tails,deg,agree,valid⟩ :=
    extract main (groups p) _ (fun _ => ⟨_,rfl⟩) joint y mem link
  exact ⟨vals,tails,valid,good pos vals tails hs hl deg agree⟩


theorem from_inner (step : S → OracleMachine.Command S R) (start : S) (profile : Digest) (q m : ℕ)
    (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^20)) (rows : Input → ℕ → Row (2^20)) :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^183) ∧
    ∀ u ∉ exc, ∀ (desc : Parent → Schema s) (layout : Parent → Layout s r 18)
      (groups : Parent → Groups g r),
    WhirLiftFreeze.Result (source desc layout groups)
      profile step start q index u comm c data z a aux →
    ∃ p first post, Located profile step start q index u comm c p first post ∧
      ∀ pos : Placement c data z r 18, desc p = schema data → Fits c data z pos (layout p) →
      ∀ (pre last suffix next final : Input) (t : Fin m → K) (x h : K),
      pre.length = L →
      chain profile multiLabel (shared u) (history step q start u).2 last m pre t →
      completed profile firstTag (last ++ suffix) next x (shared u) (history step q start u).2 →
      completed profile secondTag next final h (shared u) (history step q start u).2 →
      let v := fun i : Fin m => rows pre i.val
      inner 18 228 main.cert.A main.xs (w pre) (alpha pre) (init pre + mix v t) x h →
      ∀ y : Fin r → Row (2^20), (∀ i, y i = init pre ∨ ∃ e, y i = v e) →
      (∀ i, (y i).1 = words (groups p) 19 1 (cache step start q u) i) →
      ∃ vals tails, Measured 18 (w pre) (alpha pre) y vals tails ∧
        (¬ Identity c data (tables c data z (physical c data z pos vals)) a aux →
        ∃ i : Rep data, ∃ j : Fin (z.count i), ∃ lane,
          folded c data z (physical c data z pos vals) i j lane ≠ clear (entry (z.rows i) j) a lane) := by
  obtain ⟨exc,sz,cert⟩ := main_sound step start profile L q m w alpha init rows
  refine ⟨exc,sz.trans (WhirLiftBatch.numeric q (by decide)),?_⟩
  intro u out desc layout groups result
  obtain ⟨p,fst,post,loc,good⟩ := reduce (m := m) desc layout groups result
  refine ⟨p,fst,post,loc,?_⟩
  intro pos hs hl pre last suffix next final t x h len runs one two v innerOk
  exact good pos hs hl _ _ _ _
    (cert u out pre last suffix next final t x h len runs one two innerOk)

end
end FormalProof4FHE.HasteBoots.WhirJointBatch
