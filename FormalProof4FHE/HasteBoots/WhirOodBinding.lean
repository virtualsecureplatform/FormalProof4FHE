module
public import FormalProof4FHE.HasteBoots.WhirFoldTransfer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirOodBinding
open WhirGoldFour (K)
open WhirCandidateLedger (Candidate Candidates Slot)
open WhirFoldTransfer WhirCosetEvaluation WhirPriorScalars
open WhirBooleanRows (decode)
open WhirClassicalRounds (Certificate)
open WhirCosetFold (Block)
open WhirAuxLinear (poly)
open Finset Polynomial MeasureTheory InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {b k d r : ℕ} {agr : ℚ}

def represents (d : ℕ) (p : Candidate) (a : ℕ → K) :=
  ∀ i < 2^d, decode d p.coeff i = a i

theorem value_eq {p : Candidate} {a : ℕ → K} (deg : p.natDegree < 2^d)
    (rep : represents d p a) (z : K) : value d a z = p.eval z := by
  rw [← WhirBooleanRows.deep_eval p deg z]
  unfold value WhirSharedSumcheck.dot WhirBooleanRows.dot
  apply sum_congr rfl
  intro i hi
  rw [rep i (mem_range.mp hi)]

def polynomial (d : ℕ) (a : ℕ → K) := poly (WhirCosetEvaluation.coeffs d a)

theorem degree (d : ℕ) (a : ℕ → K) : (polynomial d a).natDegree < 2^d := by
  have pos : 0 < 2^d := by positivity
  exact (poly_degree pos _).trans_lt (by omega)

theorem represents_poly (d : ℕ) (a : ℕ → K) : represents d (polynomial d a) a := by
  intro i hi
  rw [← WhirBooleanRows.decode_encode d a i hi]
  apply WhirBooleanRows.decode_congr d _ _ hi
  intro j hj
  exact WhirAuxLinear.coeff (WhirCosetEvaluation.coeffs d a) ⟨j,hj⟩

/-- One committed word and its list certificate. -/
structure Root (d : ℕ) where
  b : ℕ
  k : ℕ
  w : K
  agr : ℚ
  cert : Certificate (2^(b+k)) (2^d) agr
  limit : cert.B ≤ 21
  width : b+k ≤ 20
  pos : 0 < b+k
  half : w^(2^(b+k-1)) = -1
  word : Fin (2^b) → Block K k

def Root.flat (root : Root d) (i : Fin (2^(root.b+root.k))) :=
  root.word ((layout root.b root.k).symm i).1 ((layout root.b root.k).symm i).2

def Root.book (root : Root d) : Candidates :=
  WhirCandidateLedger.fromCertificate root.cert root.limit root.width
    (domain root.w (root.b+root.k)) root.flat (by
      simpa using WhirCosetEvaluation.injective (b := root.b+root.k) (k := 0)
        (w := root.w) WhirGoldFour.two (by have := root.width; omega) root.pos root.half)

def Root.near (root : Root d) (a : ℕ → K) :=
  root.cert.A ≤ (univ.filter fun i => value d a (domain root.w (root.b+root.k) i) =
    root.flat i).card

theorem listed (root : Root d) (a : ℕ → K) (h : root.near a) :
    root.book.accepts (polynomial d a) := by
  refine ⟨degree d a,_,h,?_⟩
  intro i hi
  rw [← value_eq (degree d a) (represents_poly d a)]
  exact (mem_filter.mp hi).2

section
variable {F : Type} [Field F] [Fintype F]

def collision (d : ℕ) (accepts : F[X] → Prop) (z : F) :=
  ∃ p q : F[X], accepts p ∧ accepts q ∧ p.natDegree < 2^d ∧ q.natDegree < 2^d ∧
    p ≠ q ∧ p.eval z = q.eval z

def ties (d : ℕ) (p q : F[X]) :=
  univ.filter fun z : F => p.natDegree < 2^d ∧ q.natDegree < 2^d ∧ p ≠ q ∧ p.eval z = q.eval z

theorem ties_count (d : ℕ) (p q : F[X]) : (ties d p q).card ≤ 2^d-1 := by
  by_cases h : p.natDegree < 2^d ∧ q.natDegree < 2^d
  · refine (card_le_degree_of_subset_roots (p := p-q) ?_).trans
      ((natDegree_sub_le _ _).trans (by omega))
    intro z hz
    change z ∈ ties d p q at hz
    rw [ties,mem_filter] at hz
    have ne := hz.2.2.2.1
    have eq := hz.2.2.2.2
    exact (mem_roots (sub_ne_zero.mpr ne)).mpr (by rw [IsRoot.def,eval_sub,eq,sub_self])
  · have empty : ties d p q = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      rw [ties,mem_filter] at hz
      have dp := hz.2.1
      have dq := hz.2.2.1
      exact h ⟨dp,dq⟩
    simp [empty]

def cap (d : ℕ) := 2^72 * (2^d-1)

theorem collision_count {J : Type} [Fintype J] (d : ℕ) (accepts : F[X] → Prop) (slot : J → F[X])
    (covers : ∀ p, accepts p → ∃ i, slot i = p) :
    (univ.filter (collision d accepts)).card ≤ Fintype.card (J × J) * (2^d-1) := by
  let bad := fun i : J × J => ties d (slot i.1) (slot i.2)
  have sub : univ.filter (collision d accepts) ⊆ univ.biUnion bad := by
    intro z hz
    rw [mem_filter] at hz
    have h : collision d accepts z := hz.2
    unfold collision at h
    obtain ⟨p,q,hp,hq,rest⟩ := h
    obtain ⟨i,rfl⟩ := covers p hp
    obtain ⟨j,rfl⟩ := covers q hq
    refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
    unfold bad ties
    rw [mem_filter]
    exact ⟨mem_univ _,rest⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (J × J))) =>
      ties_count d (slot i.1) (slot i.2))


end

def clash (d : ℕ) (c : Candidates) := collision d c.accepts

theorem clash_count (d : ℕ) (c : Candidates) :
    (univ.filter (clash d c)).card ≤ cap d :=
  by
    unfold cap
    rw [← show Fintype.card (Slot × Slot) = 2^72 from WhirCandidateLedger.slots_card 36]
    exact collision_count d c.accepts c.slot c.covers

def matchesClaim (d : ℕ) (c : Candidates) (z y : K) (p : Candidate) :=
  c.accepts p ∧ p.natDegree < 2^d ∧ p.eval z = y

def select (d : ℕ) (c : Candidates) (z y : K) : Candidate :=
  if h : ∃ p, matchesClaim d c z y p then h.choose else 0

theorem select_eq {c : Candidates} {z y : K} {p : Candidate}
    (ok : ¬ clash d c z) (hmatch : matchesClaim d c z y p) : select d c z y = p := by
  have ex : ∃ q, matchesClaim d c z y q := ⟨p,hmatch⟩
  rw [select,dite_eq_left ex]
  obtain ⟨mem,deg,eq⟩ := ex.choose_spec
  by_contra ne
  exact ok ⟨_,_,mem,hmatch.1,deg,hmatch.2.1,ne,eq.trans hmatch.2.2.symm⟩

def pointTag := utf8 "WHIR ood point v1"

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (profile : Digest) (plan : Fin r → Request) (root : Input → View r → Root d)

theorem unique :
    ∃ exc : Set World, law exc ≤ rate q (cap d) ∧
    ∀ u ∉ exc, ∀ pre post z v,
      Ready profile pre plan u v →
      WhirGamma.completed profile pointTag pre post z (WhirSharedMachine.shared u)
        (WhirSharedMachine.history step q start u).2 →
      ∀ a, (root pre v).near a → ∀ y, value d a z = y →
        select d (root pre v).book z y = polynomial d a := by
  obtain ⟨exc,sz,good⟩ := charge profile step start q pointTag plan
    (fun pre v => clash d (root pre v).book) (cap d) (fun _ _ => clash_count _ _)
  refine ⟨exc,sz,?_⟩
  intro u out pre post z v ready done a near y eq
  exact select_eq (good u out pre post z done v ready)
    ⟨listed _ _ near,degree _ _,(value_eq (degree d a) (represents_poly d a) z).symm.trans eq⟩


open WhirSharedSumcheck (Shift folds)
open WhirMachinePrefixes WhirJointQueries

theorem numeric (small : d ≤ 13) :
    rate q (cap d) ≤ (q : ENNReal) * (1 / 2^170) := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  unfold rate cap
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^170 : ENNReal),
    ← mul_div_assoc,mul_one]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  have le : 2^72 * (2^d - 1) ≤ 2^72 * 2^13 :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) small))
  exact_mod_cast (Nat.mul_le_mul_right (2^170) le).trans
    (show (2^72 * 2^13)*2^170 ≤ WhirParameters.goldExt4Size by decide +kernel)

theorem value_congr {a e : ℕ → K} (h : ∀ i < 2^d, a i = e i) (x : K) :
    value d a x = value d e x := by
  unfold value WhirSharedSumcheck.dot
  exact sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

theorem shift_eval {c : Shift} (size : c.base.size = 2^c.vars)
    (points : c.Points) (i : Fin c.count) :
    value c.vars c.base.row (c.point i) = c.value i := by
  have h := points i
  rw [size,Shift.weights] at h
  exact h

/-- Data available before the nonce probe. The target is computed from
the next committed word and the OOD claim, with no target supplied. -/
structure Ticket (r b k : ℕ) where
  seed : Seed
  nonce : Nonce
  word : Fin (2^b) → Block K k
  alpha : Fin k → K
  pre : Input
  view : View r
  z : K
  y : K

def attempt (a : Ticket r b k) : Attempt b k :=
  ⟨a.seed,a.nonce,a.word,a.alpha,decode d (select d (root a.pre a.view).book a.z a.y).coeff⟩

variable (pick : Fin (q+1) → Log (S ⊕ R) → Ticket r b k)

/-- The history selector must identify the attempt charged by the folding bound.
Unused scalar slots of its ticket may differ from those of the verifier. -/
def coverage (t : ℕ) (a : Ticket r b k) (u : World) :=
  ∀ i : Fin (q+1), unused step start t (attempt root a) u i.val →
    (i.val = q ∨ ¬ unused step start t (attempt root a) u (i.val+1)) →
    ∀ᶠ m in Filter.atTop, attempt root (pick i (WhirCompletion.ticket step start i.val t m u)) = attempt root a

theorem coverage_target {t : ℕ} {a : Ticket r b k} {u : World}
    (h : coverage step start q root pick t a u) :
    covered step start q (fun i p => attempt root (pick i p)) t (attempt root a) u :=
  h

/-- Index zero is the OOD claim. The other entries cover the sampled
blocks. The point identities come from shift extraction. -/
def Linked (w : K) (t g d : ℕ) (a : Ticket r b k) (u : World) (c : Shift) :=
  a.seed.1.length = 32 ∧
  powPass (2^(24-g)) (block u (powInput a.seed a.nonce) 0 64) ∧
  c.vars = d ∧ c.base.size = 2^c.vars ∧
  (∃ i : Fin c.count, i.val = 0 ∧ c.point i = a.z ∧ c.value i = a.y) ∧
  ∀ j ∈ (positions a.seed a.nonce b t u).mergeSort.dedup,
    ∃ (l : Fin (2^b)) (i : Fin c.count), l.val = j ∧ i.val ≠ 0 ∧
      c.point i = domain (w^(2^k)) b l ∧
      WhirCosetFold.fold (inverses w k l) k (a.word l) a.alpha = c.value i

theorem from_shift {w : K} {t g : ℕ} {a : Ticket r b k} {u : World} {c : Shift}
    (links : Linked w t g d a u c) (points : c.Points)
    (same : ∀ i < 2^d, (attempt root a).target i = c.base.row i) :
    valid w d t g (attempt root a) u := by
  obtain ⟨len,pow,vars,size,_,hits⟩ := links
  refine ⟨len,pow,?_⟩
  intro j hj
  obtain ⟨l,i,hl,_,pt,eq⟩ := hits j hj
  refine ⟨l,hl,?_⟩
  have h := shift_eval size points i
  rw [vars,pt] at h
  rw [value_congr same,h]
  exact eq


variable {t g : ℕ}
    (params : Params b k d t agr) (grind : g = 17 ∨ g = 18)
    (cert : Certificate (2^(b+k)) (2^(d+k)) agr) (check : WhirOrdinary.Checked cert)
    (limit : cert.B ≤ 21) (read : Input → View r → WhirFoldTransfer.Frame (2^b))
    {w : K} (half : w^(2^(b+k-1)) = -1)

def source (width : b+k ≤ 20) (pos : 0 < b+k) (word : Fin (2^b) → Block K k) : Root (d+k) :=
  ⟨b,k,w,agr,cert,limit,width,pos,half,word⟩

def Pulled (src : Root (d+k)) (α : Fin k → K) (target : ℕ → K) :=
  ∃ a : ℕ → K, src.near a ∧ (∀ j < 2^d, target j = folds (List.ofFn α) a j) ∧
    ∃ i : Slot, src.book.slot i = polynomial (d+k) a

theorem pull {v : Fin (2^b) → Block K k} {α : Fin k → K} {target a : ℕ → K}
    (width : b+k ≤ 20) (pos : 0 < b+k)
    (ex : close w d cert.A v α target) (eq : ∀ i < 2^d, target i = a i) :
    Pulled (source cert limit half width pos v) α a := by
  obtain ⟨row,h,near⟩ := ex
  let src := source cert limit half width pos v
  exact ⟨row,near,fun i hi => (eq i hi).symm.trans (h i hi),
    src.book.covers _ (listed src row near)⟩

def foldCost (q : ℕ) := (q : ENNReal) * (1 / 2^189) +
  ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal ((1 / 2^130 : ℚ) : ℝ)

def cost (q : ℕ) := (q : ENNReal) * (1 / 2^170) + foldCost q

def Receipt (w : K) (t g : ℕ) (u : World) (a : Ticket r b k) (c : Shift) :=
  let log := (WhirSharedMachine.history step q start u).2
  Ready profile a.pre plan u a.view ∧
  (∃ post, WhirGamma.completed profile pointTag a.pre post a.z (WhirSharedMachine.shared u) log) ∧
  coverage step start q root pick t a u ∧
  Draws profile plan read u log k (vertices (inverses w k) a.word) a.alpha ∧
  Linked w t g d a u c

include params grind check in
/-- Only the OOD collision event ranges over candidate pairs. The query
test uses the selected polynomial with no candidate-list multiplier. -/
theorem back (small : d ≤ 13) :
    ∃ exc : Set World, law exc ≤ cost q ∧
    ∀ u ∉ exc, ∀ a c, Receipt step start q profile plan root pick read w t g u a c →
      c.Points → (root a.pre a.view).near c.base.row →
      Pulled (source cert limit half (params.2.1.trans (by decide)) params.1 a.word)
        a.alpha c.base.row := by
  obtain ⟨e1,b1,h1⟩ := unique step start q profile plan root
  obtain ⟨e2,b2,h2⟩ := WhirFoldTransfer.fixed profile plan step start q
    (fun i h => attempt root (pick i h)) params grind cert check read half
  refine ⟨e1 ∪ e2,(measure_union_le _ _).trans (add_le_add (b1.trans (numeric q small)) b2),?_⟩
  rintro u outside a c ⟨ready,⟨post,done⟩,covered,draws,links⟩ points near
  obtain ⟨_,_,vars,size,⟨i,_,pt,y⟩,_⟩ := id links
  have eq := shift_eval size points i
  rw [vars,pt,y] at eq
  have sel := h1 u (fun h => outside (Or.inl h)) a.pre post a.z a.view ready done
    c.base.row near a.y eq
  have same : ∀ j < 2^d, (attempt root a).target j = c.base.row j := by
    simp only [attempt,sel]
    exact represents_poly d c.base.row
  have ex := h2 u (fun h => outside (Or.inr h)) (attempt root a)
    (coverage_target step start q root pick covered) draws (from_shift root links points same)
  exact pull cert limit half _ _ ex same


open WhirSharedSumcheck (State Trace dot)
open WhirSharedMachine (history shared)

def row (src : Root d) (i : Slot) := decode d (src.book.slot i).coeff

theorem folds_congr (xs : List K) (a e : ℕ → K)
    (h : ∀ i < 2^(d+xs.length), a i = e i) :
    ∀ i < 2^d, folds xs a i = folds xs e i := by
  induction xs generalizing a e with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    intro i hi
    rw [List.length_cons,← Nat.add_assoc,pow_succ] at h
    unfold WhirSharedSumcheck.fold
    rw [h _ (by omega),h _ (by omega)]

theorem canonical {src : Root (d+k)} {α : Fin k → K} {target : ℕ → K}
    (h : Pulled src α target) :
    ∃ i, src.near (row src i) ∧ ∀ j < 2^d, target j = folds (List.ofFn α) (row src i) j := by
  obtain ⟨a,near,same,i,eq⟩ := h
  have rep : ∀ j < 2^(d+k), row src i j = a j := by
    unfold row
    rw [eq]
    exact represents_poly _ _
  refine ⟨i,?_,?_⟩
  · unfold Root.near
    simp only [value_congr rep]
    exact near
  · intro j hj
    exact (same _ hj).trans (folds_congr (List.ofFn α) _ _ (by
      rw [List.length_ofFn]; exact fun l hl => (rep l hl).symm) j hj)

def put (s : State K) (a : ℕ → K) : State K := {s with row := a}

def Holds (src : Root d) (s : State K) :=
  ∃ i, src.near (row src i) ∧ (put s (row src i)).Correct

/-- The same log suffices for every list slot. -/
theorem slots (P : Slot → World → Prop) (bound : ENNReal)
    (h : ∀ i, ∃ e : Set World, law e ≤ bound ∧ ∀ u ∉ e, P i u) :
    ∃ e : Set World, law e ≤ (2^36 : ENNReal) * bound ∧ ∀ u ∉ e, ∀ i, P i u := by
  choose e sz good using h
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · simpa only [Slot,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using sum_le_sum (s := univ) (fun i _ => sz i)
  · intro u out i
    exact good i u (fun hi => out (Set.mem_iUnion.mpr ⟨i,hi⟩))

variable (states : Slot → Input → View r → State K) (msg : Input → Fin 3 → K)
    (shifts : Slot → Input → View r → Shift)

def BlockTrace (u : World) (src : Root (d+k)) (α : Fin k → K) (s e : State K) :=
  e.size = 2^d ∧ ∀ i, src.near (row src i) →
    ∃ pre last, Trace profile plan (states i) msg u (history step q start u).2 (List.ofFn α)
      pre (put s (row src i)) last (put e (folds (List.ofFn α) (row src i)))

theorem block_sound :
    ∃ exc : Set World, law exc ≤ (2^36 : ENNReal) * rate q 2 ∧
    ∀ u ∉ exc, ∀ (src : Root (d+k)) (α : Fin k → K) (s e : State K) target,
      BlockTrace step start q profile plan states msg u src α s e →
      Pulled src α target → (put e target).Correct → Holds src s := by
  obtain ⟨exc,sz,good⟩ := slots _ (rate q 2)
    (fun i => WhirSharedSumcheck.rounds profile plan (states i) msg step start q)
  refine ⟨exc,sz,?_⟩
  intro u outside src α s e target tr h ok
  obtain ⟨i,near,eq⟩ := canonical h
  obtain ⟨pre,last,run⟩ := tr.2 i near
  refine ⟨i,near,good u outside i _ pre _ last _ run ?_⟩
  change dot e.size _ e.weight = e.sigma
  change dot e.size target e.weight = e.sigma at ok
  rw [← ok,dot,dot,tr.1]
  exact sum_congr rfl (fun j hj => by rw [eq j (mem_range.mp hj)]; rfl)


def ShiftTrace (u : World) (i : Slot) (c : Shift) (γ : K) :=
  ∃ pre post v, Ready profile pre plan u v ∧ shifts i pre v = c ∧
    WhirGamma.completed profile WhirSharedSumcheck.gammaTag pre post γ (shared u)
      (history step q start u).2 ∧ c.count ≤ 107

theorem shift_sound :
    ∃ exc : Set World, law exc ≤ (2^36 : ENNReal) * rate q 107 ∧
    ∀ u ∉ exc, ∀ i c γ, ShiftTrace step start q profile plan shifts u i c γ →
      (c.next γ).Correct → c.base.Correct ∧ c.Points := by
  obtain ⟨exc,sz,good⟩ := slots _ (rate q 107)
    (fun i => WhirSharedSumcheck.shifts profile plan step start q 107 (shifts i))
  refine ⟨exc,sz,?_⟩
  rintro u outside i c γ ⟨pre,post,v,ready,rfl,done,le⟩
  exact good u outside i pre post γ v ready done le

def transitionCost (q : ℕ) :=
  cost q + ((2^36 : ENNReal) * rate q 2 + (2^36 : ENNReal) * rate q 107)

def NextCheck (w : K) (t g : ℕ) (u : World) (a : Ticket r b k) (e next : State K) :=
  let dst := root a.pre a.view
  ∀ i, dst.near (row dst i) → ∃ c γ,
    Receipt step start q profile plan root pick read w t g u a c ∧
    ShiftTrace step start q profile plan shifts u i c γ ∧
    c.base = put e (row dst i) ∧ c.next γ = put next (row dst i)

include params grind check in
/-- Backward transport between consecutive committed words. The two
witnesses may be chosen after the entire trace has been seen. -/
theorem transition (small : d ≤ 13) :
    ∃ exc : Set World, law exc ≤ transitionCost q ∧
    ∀ u ∉ exc, ∀ a s e next,
      let src := source cert limit half (params.2.1.trans (by decide)) params.1 a.word
      BlockTrace step start q profile plan states msg u src a.alpha s e →
      NextCheck step start q profile plan root pick read shifts w t g u a e next →
      Holds (root a.pre a.view) next → Holds src s := by
  obtain ⟨e1,b1,h1⟩ := back step start q profile plan root pick params grind cert check limit
    read half small
  obtain ⟨e2,b2,h2⟩ := block_sound (d := d) (k := k) step start q profile plan states msg
  obtain ⟨e3,b3,h3⟩ := shift_sound step start q profile plan shifts
  refine ⟨e1 ∪ (e2 ∪ e3),(measure_union_le _ _).trans
    (add_le_add b1 ((measure_union_le _ _).trans (add_le_add b2 b3))),?_⟩
  rintro u out a s e next src run checked ⟨i,near,ok⟩
  obtain ⟨c,γ,receipt,tr,before,after⟩ := checked i near
  rw [← after] at ok
  obtain ⟨base,pts⟩ := h3 u (fun h => out (Or.inr (Or.inr h))) i c γ tr ok
  have ex := h1 u (fun h => out (Or.inl h)) a c receipt pts (by rw [before]; exact near)
  rw [before] at base ex
  exact h2 u (fun h => out (Or.inr (Or.inl h))) src a.alpha s e _ run ex base


def finalCost (q : ℕ) := foldCost q + (2^36 : ENNReal) * rate q 2

variable (lastPick : Fin (q+1) → Log (S ⊕ R) → Attempt b k)

include params grind check in
theorem terminal :
    ∃ exc : Set World, law exc ≤ finalCost q ∧
    ∀ u ∉ exc, ∀ a s e,
      let src := source cert limit half (params.2.1.trans (by decide)) params.1 a.word
      BlockTrace step start q profile plan states msg u src a.alpha s e →
      covered step start q lastPick t a u →
      Draws profile plan read u (history step q start u).2 k
        (vertices (inverses w k) a.word) a.alpha →
      valid w d t g a u → (put e a.target).Correct → Holds src s := by
  obtain ⟨e1,b1,h1⟩ := WhirFoldTransfer.fixed profile plan step start q lastPick params grind
    cert check read half
  obtain ⟨e2,b2,h2⟩ := block_sound (d := d) (k := k) step start q profile plan states msg
  refine ⟨e1 ∪ e2,(measure_union_le _ _).trans (add_le_add b1 b2),?_⟩
  intro u out a s e src run cover draws ok eq
  have ex := h1 u (fun h => out (Or.inl h)) a cover draws ok
  exact h2 u (fun h => out (Or.inr h)) src a.alpha s e a.target run
    (pull cert limit half _ _ ex (fun _ _ => rfl)) eq

structure Config (b k d t g : ℕ) where
  profile : Digest
  r : ℕ
  plan : Fin r → Request
  agr : ℚ
  params : Params b k d t agr
  grind : g = 17 ∨ g = 18
  cert : Certificate (2^(b+k)) (2^(d+k)) agr
  check : WhirOrdinary.Checked cert
  limit : cert.B ≤ 21
  read : Input → View r → WhirFoldTransfer.Frame (2^b)
  w : K
  half : w^(2^(b+k-1)) = -1
  states : Slot → Input → View r → State K
  msg : Input → Fin 3 → K

def Config.src (c : Config b k d t g) :=
  source c.cert c.limit c.half (c.params.2.1.trans (by decide)) c.params.1

structure Edge (S R : Type) (q b k d t g : ℕ) extends Config b k d t g where
  dst : Input → View r → Root d
  pick : Fin (q+1) → Log (S ⊕ R) → Ticket r b k
  shifts : Slot → Input → View r → Shift

structure Node (d : ℕ) where
  root : Root d
  state : State K

def Node.ok (x : Node d) := Holds x.root x.state

def Connects (c : Edge S R q b k d t g) (u : World) (x : Node (d+k)) (y : Node d) :=
  ∃ (a : Ticket c.r b k) (e : State K),
    x.root = c.src a.word ∧ y.root = c.dst a.pre a.view ∧
    BlockTrace step start q c.profile c.plan c.states c.msg u (c.src a.word) a.alpha x.state e ∧
    NextCheck step start q c.profile c.plan c.dst c.pick c.read c.shifts c.w t g u a e y.state

def Ends (c : Config b k d t g) (u : World) (x : Node (d+k)) :=
  ∃ (a : Attempt b k) (e : State K), x.root = c.src a.word ∧
    BlockTrace step start q c.profile c.plan c.states c.msg u (c.src a.word) a.alpha x.state e ∧
    covered step start q lastPick t a u ∧
    Draws c.profile c.plan c.read u (history step q start u).2 k
      (vertices (inverses c.w k) a.word) a.alpha ∧
    valid c.w d t g a u ∧ (put e a.target).Correct

theorem connect (c : Edge S R q b k d t g) (small : d ≤ 13) :
    ∃ exc : Set World, law exc ≤ transitionCost q ∧
    ∀ u ∉ exc, ∀ x y, Connects step start q c u x y → y.ok → x.ok := by
  obtain ⟨exc,sz,h⟩ := transition step start q c.profile c.plan c.dst c.pick c.params c.grind
    c.cert c.check c.limit c.read c.half c.states c.msg c.shifts small
  refine ⟨exc,sz,?_⟩
  rintro u out x y ⟨a,e,hx,hy,run,next⟩ ok
  unfold Node.ok at ok ⊢
  rw [hx]
  rw [hy] at ok
  exact h u out a x.state e y.state run next ok

theorem finish (c : Config b k d t g) :
    ∃ exc : Set World, law exc ≤ finalCost q ∧
    ∀ u ∉ exc, ∀ x, Ends step start q lastPick c u x → x.ok := by
  obtain ⟨exc,sz,h⟩ := terminal step start q c.profile c.plan c.params c.grind c.cert c.check
    c.limit c.read c.half c.states c.msg lastPick
  refine ⟨exc,sz,?_⟩
  rintro u out x ⟨a,e,hx,run,cover,draws,ok,eq⟩
  unfold Node.ok
  rw [hx]
  exact h u out a x.state e run cover draws ok eq


structure Auxiliary (S R : Type) (q g : ℕ) where
  first : Edge S R q 15 2 13 106 g
  second : Edge S R q 13 3 10 78 g
  third : Edge S R q 12 3 7 47 g
  last : Config 13 1 6 34 g
  pick : Fin (q+1) → Log (S ⊕ R) → Attempt 13 1

def Chain (cfg : Auxiliary S R q g) (u : World) (x : Node 15) :=
  ∃ (y : Node 13) (z : Node 10) (l : Node 7),
    Connects step start q cfg.first u x y ∧
    Connects step start q cfg.second u y z ∧
    Connects step start q cfg.third u z l ∧
    Ends step start q cfg.pick cfg.last u l

def chainCost (q : ℕ) :=
  transitionCost q + (transitionCost q + (transitionCost q + finalCost q))

/-- All four auxiliary rounds use the same machine and oracle.
The intermediate nodes do not include a chosen polynomial. -/
theorem chain (cfg : Auxiliary S R q g) :
    ∃ exc : Set World, law exc ≤ chainCost q ∧
    ∀ u ∉ exc, ∀ x, Chain step start q cfg u x → x.ok := by
  obtain ⟨a,sa,ha⟩ := connect step start q cfg.first (by decide)
  obtain ⟨b,sb,hb⟩ := connect step start q cfg.second (by decide)
  obtain ⟨c,sc,hc⟩ := connect step start q cfg.third (by decide)
  obtain ⟨f,sf,hf⟩ := finish step start q cfg.pick cfg.last
  refine ⟨a ∪ (b ∪ (c ∪ f)),(measure_union_le _ _).trans (add_le_add sa
    ((measure_union_le _ _).trans (add_le_add sb ((measure_union_le _ _).trans
      (add_le_add sc sf))))),?_⟩
  rintro u out x ⟨y,z,l,xy,yz,zl,last⟩
  exact ha u (fun h => out (Or.inl h)) x y xy
    (hb u (fun h => out (Or.inr (Or.inl h))) y z yz
      (hc u (fun h => out (Or.inr (Or.inr (Or.inl h)))) z l zl
        (hf u (fun h => out (Or.inr (Or.inr (Or.inr h)))) l last)))


open WhirParameters (goldExt4Size)
theorem chain_numeric :
    chainCost q ≤ (q : ENNReal) * (1 / 2^168) + ((q+1 : ℕ) : ENNReal) * (1 / 2^128) := by
  have term : ENNReal.ofReal ((1 / 2^130 : ℚ) : ℝ) = 1 / 2^130 := by
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat]
  have coeff : 3 * (1 / 2^170 : ENNReal) + 4 * (1 / 2^189 : ENNReal) +
      2^36 * ((4 * 2 + 3 * 107 : ENNReal) / goldExt4Size) ≤ (1 / 2^168 : ENNReal) := by
    have nz : 0 < goldExt4Size := by decide +kernel
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_div, goldExt4Size, WhirParameters.goldilocksPrime]
  have four : (4 : ENNReal) * (1 / 2^130) = 1 / 2^128 := by
    rw [← mul_div_assoc,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness)]
    norm_num
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left coeff (show (0:ENNReal) ≤ q from bot_le))
    (le_refl (((q+1 : ℕ) : ENNReal) * (1 / 2^128))))
  apply le_of_eq
  unfold chainCost transitionCost cost finalCost foldCost rate
  rw [term,← four]
  simp only [Nat.cast_ofNat,div_eq_mul_inv]
  ring

end
end FormalProof4FHE.HasteBoots.WhirOodBinding
