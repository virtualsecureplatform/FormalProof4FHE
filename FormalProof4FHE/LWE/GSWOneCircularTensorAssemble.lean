import FormalProof4FHE.LWE.GSWOneCircularTensorPivot
import FormalProof4FHE.LWE.GSWOneCircularTensorRemix

/-! # Assembling a nonsingular relation matrix with fixed public trial lists -/

open Matrix OracleComp
open scoped BigOperators FormalProof4FHE ENNReal Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Assemble
open Recycle Fraction Remix

variable {α β : Type}

theorem pick (S : Finset α) (T : Finset β) (ht : T.Nonempty) (f : α → β → Prop)
    (p : ℕ) (h : ∀ x ∈ S, T.card ≤ p * (T.filter (f x)).card) :
    ∃ y ∈ T, S.card ≤ p * (S.filter fun x ↦ f x y).card := by
  obtain ⟨y,hy,hm⟩ := Finset.exists_max_image T
    (fun y ↦ (S.filter fun x ↦ f x y).card) ht
  refine ⟨y,hy, Nat.le_of_mul_le_mul_left ?_ (Finset.card_pos.mpr ht)⟩
  calc
    T.card * S.card = ∑ _ ∈ S, T.card := by simp [mul_comm]
    _ ≤ ∑ x ∈ S, p * (T.filter (f x)).card := Finset.sum_le_sum h
    _ = ∑ z ∈ T, p * (S.filter fun x ↦ f x z).card := by
      simp only [Finset.card_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ ∈ T, p * (S.filter fun x ↦ f x y).card :=
      Finset.sum_le_sum fun z hz ↦ Nat.mul_le_mul_left _ (hm z hz)
    _ = _ := by simp

theorem cover (S : Finset α) (T : Finset β) (ht : T.Nonempty) (f : α → β → Prop)
    (p : ℕ) (h : ∀ x ∈ S, T.card ≤ p * (T.filter (f x)).card) (t : ℕ) :
    ∃ l : List β, l.length = t ∧ (∀ y ∈ l, y ∈ T) ∧
      (t+p) * (S.filter fun x ↦ ∀ y ∈ l, ¬ f x y).card ≤ p * S.card := by
  induction t with
  | zero => exact ⟨[],by simp⟩
  | succ t ih =>
    obtain ⟨l,hl,hm,hb⟩ := ih
    let R := S.filter fun x ↦ ∀ y ∈ l, ¬ f x y
    obtain ⟨y,hy,he⟩ := pick R T ht f p (fun x hx ↦ h x (Finset.mem_filter.mp hx).1)
    refine ⟨y::l,by simp [hl],by simpa using And.intro hy hm,?_⟩
    have eq : (S.filter fun x ↦ ∀ z ∈ y::l, ¬ f x z) = R.filter fun x ↦ ¬ f x y := by
      ext x
      simp [R,and_left_comm,and_comm]
    rw [eq]
    have hc := Finset.card_filter_add_card_filter_not (s := R) (fun x ↦ f x y)
    change (t+p) * R.card ≤ _ at hb
    nlinarith [Nat.mul_le_mul_left (t+p) hc.le, Nat.mul_le_mul_left (t+p) hc.ge]

variable {q n r m : ℕ}

abbrev Basis (r : ℕ) := Matrix (Index r) (Index r) ℤ

def normal (B : Basis r) (c : Index r) : Rect r r :=
  Matrix.of fun i j ↦ B.adjugate c (i,j)

def flat (Z : Rect r r) : Coeff r := fun t ↦ Z t.1 t.2

theorem test_det (B : Basis r) (c : Index r) (Z : Rect r r) :
    (B.updateCol c (flat Z)).det = score (normal B c) Z := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp only [mulVec,dotProduct,Index,Fintype.sum_prod_type,flat,score,normal,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem nonzero (B : Basis r) (c : Index r) (hd : B.det ≠ 0) : normal B c ≠ 0 := by
  intro hz
  let Z : Rect r r := Matrix.of fun i j ↦ B (i,j) c
  have he : B.updateCol c (flat Z) = B := by
    ext a b
    by_cases h : b = c
    · subst b
      rw [Matrix.updateCol_self]
      rfl
    · rw [Matrix.updateCol_ne h]
  apply hd
  rw [← he, test_det, hz]
  simp [score]

abbrev Solver (q n m : ℕ) := Mask q n m × Mask q n m → Rect m m
abbrev Tape (r m : ℕ) := List (Index r × List (Draw r m))

def pool (r m s : ℕ) := box r m s ×ˢ box r m s

def limit (r L s : ℕ) := r * (r * ((s+(r+2)) * (s+(r+2)) * L))

variable [NeZero q] (F : Solver q n m) (L s : ℕ) (A : Mask q n r)

def solves (p : Draw r m) :=
  hit (key (rows.symm A) p) (F (key (rows.symm A) p)) L

def column (p : Draw r m) := result p (F (key (rows.symm A) p))

def accepts (B : Basis r) (c : Index r) (p : Draw r m) :=
  solves F L A p ∧ score (normal B c) (column F A p) ≠ 0

def rich (P : ℕ) :=
  Function.Surjective (LeftoverHash.binarySubsetSum (rows.symm A)) ∧
    (pool r m s).card ≤ P * ((pool r m s).filter (solves F L A)).card

theorem enough (P : ℕ) (h : rich F L s A P) (hs : 0 < s)
    (hw : 2 * (r*m*2) * (r+2) ≤ s) (B : Basis r) (c : Index r) (hd : B.det ≠ 0) :
    (pool r m (s+(r+2))).card ≤
      8 * P * ((pool r m (s+(r+2))).filter (accepts F L A B c)).card := by
  have hp : 0 < (pool r m s).card := by
    rw [pool, Finset.card_product, box_card]
    positivity
  apply Nat.le_of_mul_le_mul_right _ hp
  have he := box_escape (rows.symm A) h.1 _ (nonzero B c hd) L s hw F
  calc
    _ = (pool r m s).card * (pool r m (s+(r+2))).card := mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_right _ h.2
    _ = P * (((pool r m s).filter (solves F L A)).card * (pool r m (s+(r+2))).card) :=
      mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left P he
    _ = _ := by
      have heq : ((box r m (s+(r+2)) ×ˢ box r m (s+(r+2))).filter fun p ↦
          hit (key (rows.symm A) p) (F (key (rows.symm A) p)) L ∧
          score (normal B c) (result p (F (key (rows.symm A) p))) ≠ 0) =
          (pool r m (s+(r+2))).filter (accepts F L A B c) := by
        ext p
        simp only [Finset.mem_filter, accepts, solves, column, pool]
      rw [heq]
      unfold pool
      ring

instance (p : Draw r m) : Decidable (solves F L A p) := by
  unfold solves hit valid
  infer_instance

def insert (B : Basis r) (c : Index r) : List (Draw r m) → Basis r
  | [] => B
  | p :: ps =>
    if solves F L A p ∧ score (normal B c) (column F A p) ≠ 0 then
      B.updateCol c (flat (column F A p))
    else insert B c ps

def run : Tape r m → Basis r
  | [] => 1
  | (c,ps) :: rest => insert F L A (run rest) c ps

def sound (B : Basis r) (I : List (Index r)) :=
  B.det ≠ 0 ∧ ∀ a ∈ I,
    (∀ i j, imageAt (rows.symm A) (fun t ↦ B t a) i j = 0) ∧
      (∑ t, (B t a).natAbs) ≤ limit r L s

omit [NeZero q] in
theorem extend (B : Basis r) (I : List (Index r)) (c : Index r)
    (h : sound L s A B I) (p : Draw r m) (hp : p ∈ pool r m (s+(r+2)))
    (ha : accepts F L A B c p) :
    sound L s A (B.updateCol c (flat (column F A p))) (c::I) := by
  refine ⟨by rw [test_det]; exact ha.2, ?_⟩
  intro a ia
  by_cases e : a = c
  · subst a
    simp only [Matrix.updateCol_self]
    refine ⟨preserves (rows.symm A) p.1 p.2 _ ha.1.2.1, ?_⟩
    have hb (X : Rect r m) (hx : X ∈ box r m (s+(r+2))) (i j) :
        (X i j).natAbs ≤ s+(r+2) := by
      have := (in_box _ _).mp hx i j
      omega
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    rw [Fintype.sum_prod_type]
    exact (Remix.bound _ _ _ _ (hb _ hx) (hb _ hy)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha.1.2.2)))
  · simp only [Matrix.updateCol_ne e]
    exact h.2 a ((List.mem_cons.mp ia).resolve_left e)

omit [NeZero q] in
theorem insert_ok (B : Basis r) (I : List (Index r)) (c : Index r)
    (h : sound L s A B I) (ps : List (Draw r m))
    (hp : ∀ p ∈ ps, p ∈ pool r m (s+(r+2)))
    (ha : ¬ ∀ p ∈ ps, ¬ accepts F L A B c p) :
    sound L s A (insert F L A B c ps) (c::I) := by
  induction ps with
  | nil => simp at ha
  | cons p ps ih =>
    rw [insert]
    split
    next he => exact extend F L s A B I c h p (hp p (by simp)) he
    next he =>
      apply ih (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))
      exact fun hn ↦ ha (by simpa using And.intro (show ¬ accepts F L A B c p from he) hn)

def Sized (r m s t : ℕ) (I : List (Index r)) (l : Tape r m) :=
  l.map Prod.fst = I ∧ ∀ z ∈ l, z.2.length = t ∧ ∀ p ∈ z.2, p ∈ pool r m (s+(r+2))

theorem assemble (P D : ℕ) (hp : 0 < P) (hs : 0 < s)
    (hw : 2 * (r*m*2) * (r+2) ≤ s) (S : Finset (Mask q n r))
    (hr : ∀ M ∈ S, rich F L s M P) (I : List (Index r)) :
    ∃ l : Tape r m, Sized r m s (D*(8*P)) I l ∧
      ∃ K ⊆ S, (∀ M ∈ K, sound L s M (run F L M l) I) ∧
        D * S.card ≤ D * K.card + I.length * S.card := by
  induction I with
  | nil =>
    refine ⟨[],by simp [Sized],S,Finset.Subset.refl _,?_,by simp⟩
    intro M _
    simp [sound,run]
  | cons c I ih =>
    obtain ⟨l,⟨hl,hl'⟩,K,hk,hg,he⟩ := ih
    let T := pool r m (s+(r+2))
    have ht : T.Nonempty := by
      unfold T
      rw [← Finset.card_pos,pool,Finset.card_product,box_card]
      positivity
    let f := fun M p ↦ accepts F L M (run F L M l) c p
    obtain ⟨ps,hps,hmem,hb⟩ := cover K T ht f (8*P)
      (fun M hM ↦ enough F L s M P (hr M (hk hM)) hs hw _ c (hg M hM).1) (D*(8*P))
    let fail := fun M ↦ ∀ p ∈ ps, ¬ f M p
    let G := K.filter fun M ↦ ¬ fail M
    refine ⟨(c,ps)::l, ⟨by simp [hl],?_⟩, G, Finset.Subset.trans
      (Finset.filter_subset _ _) hk, ?_, ?_⟩
    · simpa using And.intro (And.intro hps hmem) hl'
    · intro M hm
      obtain ⟨hM,ha⟩ := Finset.mem_filter.mp hm
      exact insert_ok F L s M _ I c (hg M hM) ps hmem ha
    · have hcount : (K.filter fail).card + G.card = K.card :=
        Finset.card_filter_add_card_filter_not fail
      have hmiss : D * (K.filter fail).card ≤ S.card := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*P by positivity)
        refine le_trans ?_ (hb.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hk)))
        change _ ≤ _ * (K.filter fail).card
        rw [← mul_assoc, mul_comm (8*P) D]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      rw [List.length_cons, Nat.add_mul, one_mul]
      nlinarith [congrArg (D * ·) hcount]

noncomputable def order (r : ℕ) := (Finset.univ : Finset (Index r)).toList

def rounds (r P : ℕ) := (2*(r*r+1))*(8*P)

theorem half (P : ℕ) (hp : 0 < P) (hs : 0 < s)
    (hw : 2 * (r*m*2) * (r+2) ≤ s) (S : Finset (Mask q n r))
    (hr : ∀ M ∈ S, rich F L s M P) :
    ∃ l : Tape r m, Sized r m s (rounds r P) (order r) l ∧
      S.card ≤ 2 * (S.filter fun M ↦ sound L s M (run F L M l) (order r)).card := by
  obtain ⟨l,hl,K,hk,hg,he⟩ := assemble F L s P (2*(r*r+1)) hp hs hw S hr (order r)
  refine ⟨l,hl,le_trans (b := 2*K.card) ?_ (Nat.mul_le_mul_left 2
    (Finset.card_le_card fun M hm ↦ Finset.mem_filter.mpr ⟨hk hm,hg M hm⟩))⟩
  rw [show (order r).length = r*r by simp [order,Index]] at he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r*r+1 by omega)
  nlinarith

omit [NeZero q] in
theorem total (B : Basis r) (h : sound L s A B (order r)) :
    cost (fromMatrix 0 B) ≤ r*r * limit r L s := by
  rw [cost, Finset.sum_comm]
  refine le_trans (b := ∑ _ : Fin (r*r), limit r L s) ?_ (by simp)
  refine Finset.sum_le_sum fun a _ ↦ ?_
  exact (h.2 (finProdFinEquiv.symm a) (by simp [order])).2

open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (candidate)

structure Search where
  size : ℕ → ℕ
  cap : ℕ → ℕ
  side : ℕ → ℕ
  factor : ℕ → ℕ
  solver : ∀ k, Solver (modulus k) (dimension k) (size k)
  positive : ∀ k, 0 < factor k
  nonempty : ∀ k, 0 < side k
  wide : ∀ k, 2 * (width k * size k * 2) * (width k+2) ≤ side k

variable (G : Search)

def eligible (k : ℕ) (M : Pivot.Input k) :=
  rich (G.solver k) (G.cap k) (G.side k) M (G.factor k)

noncomputable def population (k : ℕ) := Finset.univ.filter (eligible G k)

theorem tapes (k : ℕ) :
    ∃ l : Tape (width k) (G.size k),
      Sized (width k) (G.size k) (G.side k) (rounds (width k) (G.factor k)) (order (width k)) l ∧
      (population G k).card ≤ 2 * ((population G k).filter fun M ↦
        sound (G.cap k) (G.side k) M (run (G.solver k) (G.cap k) M l) (order (width k))).card :=
  half (G.solver k) (G.cap k) (G.side k) (G.factor k)
  (G.positive k) (G.nonempty k) (G.wide k) (population G k)
  (fun _ hm ↦ (Finset.mem_filter.mp hm).2)

noncomputable def advice (k : ℕ) := (tapes G k).choose

theorem size_bound (k : ℕ) :
    Sized (width k) (G.size k) (G.side k) (rounds (width k) (G.factor k))
      (order (width k)) (advice G k) :=
  (tapes G k).choose_spec.1

noncomputable def buildMatrix (k : ℕ) (M : Pivot.Input k) :=
  run (G.solver k) (G.cap k) M (advice G k)

def fits (k : ℕ) := width k * width k * limit (width k) (G.cap k) (G.side k) *
  (narrowPrecision k * narrowPrecision k) + 1 + dimension k ≤ precision k

noncomputable def share (k : ℕ) := Pr[eligible G k | $ᵗ Pivot.Input k].toReal

theorem share_le (k : ℕ) (hf : fits G k) :
    share G k ≤ 2 * Pivot.success (buildMatrix G) k := by
  have hc : (population G k).card ≤
      2 * (Finset.univ.filter (Pivot.fit (buildMatrix G) k)).card := by
    refine (tapes G k).choose_spec.2.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro M hm
    have h := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_,?_⟩
    · exact fun a ↦ (h.2 a (by simp [order])).1
    · exact (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (total _ _ _ _ h)) _) _).trans hf
  rw [share, Pivot.success, probEvent_uniformSample, probEvent_uniformSample,
    ENNReal.toReal_div, ENNReal.toReal_div, ← mul_div_assoc]
  simp only [ENNReal.toReal_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold population at hc
  exact_mod_cast hc

theorem circular_of_hits (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hf : ∀ᶠ k in Filter.atTop, fits G k)
    (hp : ∀ᶠ k in Filter.atTop, 4 ≤ ((P.eval k:ℕ):ℝ) * share G k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials P u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix G))) P))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Pivot.circular_of_relations (buildMatrix G) P D ?_ hz hc
  filter_upwards [hp,hf] with k hh ht
  have h := mul_le_mul_of_nonneg_left (share_le G k ht) (Nat.cast_nonneg (α := ℝ) (P.eval k))
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Assemble
