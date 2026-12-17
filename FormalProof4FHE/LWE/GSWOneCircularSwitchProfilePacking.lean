import FormalProof4FHE.LWE.GSWOneCircularSwitchProfileNoise

/-! # Simultaneous control of the diagonal in the fresh one-column comparison -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.Packing
open GSWSampling Restriction Prediction Extrapolate Interaction Security
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWSelfKey

section Selection
variable {I : Type} [Fintype I] [DecidableEq I] (D : I → ℝ) (H : I → I → ℝ)

noncomputable def loadRow (p : I → ℝ) (i : I) :=
  ∑ t ∈ Finset.univ.erase i, p t * (H i t)^2

noncomputable def objective (p : I → ℝ) :=
  ∑ i, p i / D i * (D i - 2 * loadRow H p i)

/-- The off-diagonal sum excludes the coordinate being rounded in its own row. -/
theorem interpolate (p : I → ℝ) (u : I) :
    objective D H p = (1-p u) * objective D H (Function.update p u 0) +
      p u * objective D H (Function.update p u 1) := by
  simp only [objective,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = u
  · subst i
    have he (v : ℝ) : loadRow H (Function.update p u v) u = loadRow H p u := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
    rw [he,he,Function.update_self,Function.update_self]
    ring
  rw [Function.update_of_ne hi,Function.update_of_ne hi]
  have he : loadRow H p i = (1-p u) * loadRow H (Function.update p u 0) i +
      p u * loadRow H (Function.update p u 1) i := by
    simp only [loadRow,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t = u
    · subst t
      rw [Function.update_self,Function.update_self]
      ring
    rw [Function.update_of_ne ht,Function.update_of_ne ht]
    ring
  rw [he]
  ring

theorem rounding (S : Finset I) (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    ∃ v : I → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i ∈ S, v i = 0 ∨ v i = 1) ∧ objective D H p ≤ objective D H v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,hp,by simp,le_rfl⟩
  | @insert u S hu ih =>
    obtain ⟨y,hy,hb,hle⟩ := ih
    have hex : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
        objective D H y ≤ objective D H (Function.update y u b) := by
      have he := interpolate D H y u
      obtain ⟨h0,h1⟩ := hy u
      rcases le_total (objective D H (Function.update y u 0))
          (objective D H (Function.update y u 1)) with h|h
      · exact ⟨1,.inr rfl,by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1)]⟩
      exact ⟨0,.inl rfl,by nlinarith [mul_le_mul_of_nonneg_left h h0]⟩
    obtain ⟨b,ha,he⟩ := hex
    refine ⟨Function.update y u b,?_,?_,hle.trans he⟩
    · intro i
      by_cases hi : i = u
      · subst i
        rw [Function.update_self]
        rcases ha with rfl|rfl <;> simp
      rw [Function.update_of_ne hi]
      exact hy i
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rwa [Function.update_self]
    rw [Function.update_of_ne (show i ≠ u by rintro rfl; contradiction)]
    exact hb i hi

theorem fractional {B : ℝ} (hb : 0 < B) (hd : ∀ i, 0 ≤ D i)
    (h : ∀ t, ∑ i, (H i t)^2 ≤ B) :
    ∑ i, D i ≤ 8*B * objective D H (fun i ↦ D i / (4*B)) := by
  let p := fun i ↦ D i / (4*B)
  have hp (i : I) : 0 ≤ p i := div_nonneg (hd _) (by positivity)
  have hr (i : I) : 0 ≤ loadRow H p i :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp _) (sq_nonneg _)
  have ht : ∑ i, loadRow H p i ≤ (∑ i, D i)/4 := by
    refine le_trans (b := ∑ i, ∑ t, p t * (H i t)^2) (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ ↦ mul_nonneg (hp _) (sq_nonneg _))) ?_
    rw [Finset.sum_comm,Finset.sum_div]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (h t) (hp t)).trans_eq ?_
    unfold p
    field_simp
  have he : ∑ i, (D i - 2 * loadRow H p i) ≤ 4*B * objective D H p := by
    rw [objective,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : D i = 0
    · simp only [hi,div_zero,zero_mul,zero_sub]
      linarith [hr i]
    rw [← mul_assoc,show 4*B * (p i / D i) = 1 by unfold p; field_simp,one_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at he
  change ∑ i, D i ≤ 8*B * objective D H p
  linarith

def strong (S : Finset I) :=
  ∀ i ∈ S, 2 * ∑ t ∈ S.erase i, (H i t)^2 < D i

theorem integral (hd : ∀ i, 0 ≤ D i) (v : I → ℝ) (hv : ∀ i, v i = 0 ∨ v i = 1) :
    ∃ S : Finset I, strong D H S ∧ objective D H v ≤ S.card := by
  let S := Finset.univ.filter fun i ↦ v i = 1 ∧ 2 * loadRow H v i < D i
  have hv' (i : I) : 0 ≤ v i := by rcases hv i with h|h <;> simp [h]
  have hn (i : I) : 0 ≤ loadRow H v i :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hv' _) (sq_nonneg _)
  refine ⟨S,?_,?_⟩
  · intro i hi
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2))
      (Finset.mem_filter.mp hi).2.2
    have hs : S.erase i ⊆ Finset.univ.erase i :=
      Finset.erase_subset_erase i (Finset.subset_univ S)
    refine le_trans (b := ∑ t ∈ S.erase i, v t * (H i t)^2)
      (Finset.sum_le_sum fun t ht ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ mul_nonneg (hv' _) (sq_nonneg _)))
    rw [(Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2.1,one_mul]
  rw [objective]
  refine le_trans (b := ∑ i, if i ∈ S then (1:ℝ) else 0)
    (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
  by_cases hi : i ∈ S
  · obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hi).2
    rw [ite_eq_left hi,h1,one_div,inv_mul_le_iff₀ (by linarith [hn i] : 0 < D i)]
    linarith [hn i]
  rw [ite_eq_right hi]
  rcases hv i with h|h
  · simp [h]
  have h1 : D i ≤ 2 * loadRow H v i :=
    le_of_not_gt fun he ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,he⟩)
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hv' i) (hd i)) (sub_nonpos.mpr h1)

theorem select {B : ℝ} (hb : 0 < B) (hd : ∀ i, 0 ≤ D i)
    (hu : ∀ i, D i ≤ B) (h : ∀ t, ∑ i, (H i t)^2 ≤ B) :
    ∃ S : Finset I, strong D H S ∧ ∑ i, D i ≤ 8*B * S.card := by
  obtain ⟨v,_,hv,he⟩ := rounding D H Finset.univ (fun i ↦ D i / (4*B))
    (fun i ↦ ⟨div_nonneg (hd i) (by positivity),
      (div_le_one (by positivity : 0 < 4*B)).mpr (by linarith [hu i])⟩)
  obtain ⟨S,hs,hcard⟩ := integral D H hd v (fun i ↦ hv i (Finset.mem_univ _))
  exact ⟨S,hs,(fractional D H hb hd h).trans
    (mul_le_mul_of_nonneg_left (he.trans hcard) (by positivity))⟩

variable (z : I → ℝ) (η B : ℝ)

def large (S : Finset I) :=
  η^2 * Fintype.card I ≤ 8*B * S.card ∧
  (∀ i ∈ S, η < |z i|) ∧ strong (fun i ↦ (z i)^2) H S

def supported (i : I) := ∃ S, i ∈ S ∧ large H z η B S

open scoped Classical in
noncomputable def retain (i : I) := if supported H z η B i then z i else 0

open scoped Classical in
noncomputable def lost (i : I) :=
  if η < |z i| ∧ ¬ supported H z η B i then (z i)^2 else 0

/-- Apply the selection lemma to all large entries that belong to no
suitable set. Any set extracted there must itself be too small. -/
theorem lost_sq (hb : 0 < B) (hu : ∀ i, (z i)^2 ≤ B)
    (h : ∀ t, ∑ i, (H i t)^2 ≤ B) :
    ∑ i, lost H z η B i ≤ η^2 * Fintype.card I := by
  classical
  obtain ⟨S,hs,hc⟩ := select (lost H z η B) H hb
    (fun _ ↦ by unfold lost; split <;> positivity)
    (fun i ↦ by unfold lost; split; exact hu i; exact hb.le) h
  refine hc.trans ?_
  by_contra! he
  have hx (i : I) (hi : i ∈ S) : η < |z i| ∧ ¬ supported H z η B i := by
    have ht := hs i hi
    by_contra hn
    rw [lost,ite_eq_right hn] at ht
    exact (not_lt.mpr (by positivity)) ht
  have hl : large H z η B S := by
    refine ⟨he.le,fun i hi ↦ (hx i hi).1,fun i hi ↦ ?_⟩
    have ht := hs i hi
    rwa [lost,ite_eq_left (hx i hi)] at ht
  have hn : S.Nonempty := by
    by_contra! hn
    rw [hn,Finset.card_empty,Nat.cast_zero,mul_zero] at he
    exact (not_lt.mpr (by positivity)) he
  obtain ⟨i,hi⟩ := hn
  exact (hx i hi).2 ⟨S,hi,hl⟩

theorem prune [Nonempty I] (he : 0 ≤ η) (hb : 0 < B) (hu : ∀ i, (z i)^2 ≤ B)
    (h : ∀ t, ∑ i, (H i t)^2 ≤ B) :
    (𝔼 i, |z i - retain H z η B i|) ≤ 2*η := by
  classical
  let f := fun i ↦ if η < |z i| ∧ ¬ supported H z η B i then |z i| else 0
  have hs : (𝔼 i, (f i)^2) ≤ η^2 := by
    have ht (i : I) : (f i)^2 = lost H z η B i := by
      simp only [f,lost]
      split <;> simp
    simp_rw [ht]
    rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)]
    exact lost_sq H z η B hb hu h
  have hv := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1:ℝ)) f
  simp only [one_mul,one_pow,Fintype.expect_const] at hv
  have hv' := le_of_sq_le_sq (hv.trans hs) he
  refine le_trans (b := 𝔼 i, (η + f i)) (Finset.expect_le_expect fun i _ ↦ ?_) ?_
  · by_cases hi : supported H z η B i
    · simp [retain,hi,f,he]
    by_cases ht : η < |z i|
    · simp [retain,hi,f,ht,he]
    simp [retain,hi,f,ht,le_of_not_gt ht]
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  linarith

/-- Any matrix with these row bounds requires a subspace of dimension
at least two thirds of the order to contain its rows. -/
theorem dimension_bound (S : Finset I) (hs : strong (fun i ↦ (z i)^2) H S)
    (X : S → EuclideanSpace ℝ S) (U : Submodule ℝ (EuclideanSpace ℝ S))
    (hm : ∀ i, X i ∈ U) (hx : ∀ i, X i i = z i)
    (ho : ∀ i t : S, t ≠ i → |X i t| ≤ H i t) :
    2 * (S.card : ℝ) ≤ 3 * Module.finrank ℝ U := by
  have ht (i : S) : 2 ≤ 3 * (Diagonal.leverage U i)^2 := by
    have h1 := hs i i.property
    have h2 : ∑ t ∈ Finset.univ.erase i, (X i t)^2 ≤
        ∑ t ∈ S.erase i.val, H i t ^ 2 := by
      let f : S ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
      refine le_trans (b := ∑ t ∈ Finset.univ.erase i, H i (f t) ^ 2)
        (Finset.sum_le_sum fun t h ↦ ?_) ?_
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ho i t (Finset.mem_erase.mp h).1) 2
      rw [← Finset.sum_map _ f (fun t ↦ H i t ^ 2)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
      intro t h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_erase.mpr ⟨fun e ↦ (Finset.mem_erase.mp ha).1 (Subtype.ext e),a.property⟩
    have hn : 2 * ‖X i‖^2 < 3 * (X i i)^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs,sq_abs]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),hx]
      linarith
    have hp := Diagonal.pointwise U (X i) i
    have he : Diagonal.project U (X i) = X i :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨_,hm i⟩ : U))
    rw [he] at hp
    have hq := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,mul_pow] at hq
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h.le (sq_nonneg ‖X i‖)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ht i
  rw [← Finset.mul_sum,Diagonal.total] at h
  simpa [mul_comm] using h

end Selection

open Noise
variable {k : ℕ}

local notation "Secret" => Bits (dimension k)
local notation "PhaseK" => Bits (dimension k) → Fin (count k) → ZMod (modulus k)
local notation "MatK" => Masks (modulus k) (dimension k) (count k)
local notation "FK" => Mask.smooth (native k) (publicSamples k) (fresh k)

noncomputable def tolerance (k : ℕ) : ℝ := (1/2)^slack k

variable (D : ViewObserver k) (l : Fin (count k))
  (a b : Bits (dimension k) → Fin (count k) → ZMod (modulus k))
  (A : Masks (modulus k) (dimension k) (count k))

noncomputable def changes :=
  kept l (FK D) a b (Noise.cutoff k (tolerance k)) A

noncomputable def entries (s t : Secret) :=
  gap l (fun _ ↦ a s l) (fun _ ↦ b s l) (profile l (FK D) A (exterior a t A)) s

noncomputable def packed :=
  retain (table l (FK D) a A) (changes D l a b A) (tolerance k) (2^k)

theorem changes_bound (s : Secret) : (changes D l a b A s)^2 ≤ (2:ℝ)^k := by
  have h (Y x) : FK D Y x ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    change _ ≤ (1:ℝ≥0∞).toReal
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  have he : |changes D l a b A s| ≤ 1 := by
    unfold changes kept
    split
    · refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
      have hu : value a (FK D) s (Local.splice l A B) ∈ Set.Icc (0:ℝ) 1 := h _ _
      have hv : value b (FK D) s (Local.splice l A B) ∈ Set.Icc (0:ℝ) 1 := h _ _
      rw [change,abs_sub_le_iff]
      exact ⟨(sub_le_self _ hv.1).trans hu.2,(sub_le_self _ hu.1).trans hv.2⟩
    simp
  rw [← sq_abs]
  exact (pow_le_one₀ (abs_nonneg _) he).trans (one_le_pow₀ (by norm_num))

theorem removed (hk : 1 ≤ k) :
    (𝔼 s, |changes D l a b A s - packed D l a b A s|) ≤ 2 * tolerance k := by
  exact prune _ _ _ _ (by unfold tolerance; positivity) (by positivity)
    (changes_bound D l a b A) (fun t ↦ native_energy hk D l A (exterior a t A))

noncomputable def rows (S : Finset Secret) (i : S) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (fun t : S ↦ entries D l a b A i t)

theorem witness (hj : ∀ s j, j ≠ l → a s j = b s j)
    (s : Secret) (hs : packed D l a b A s ≠ 0) :
    ∃ S : Finset Secret, s ∈ S ∧
      tolerance k ^ 2 * Fintype.card Secret ≤ 8 * (2:ℝ)^k * S.card ∧
      (∀ t ∈ S, exceptional l (FK D) a (Noise.cutoff k (tolerance k)) A t ∧
        tolerance k < |entries D l a b A t t|) ∧
      2 * (S.card : ℝ) ≤ 3 * Module.finrank ℝ
        (Submodule.span ℝ (Set.range (rows D l a b A S))) := by
  classical
  unfold packed retain at hs
  split at hs
  next h =>
    obtain ⟨S,hS,hsize,ht,hd⟩ := h
    have he (t : Secret) (hi : t ∈ S) :
        exceptional l (FK D) a (Noise.cutoff k (tolerance k)) A t ∧
        entries D l a b A t t = changes D l a b A t := by
      have hb := ht t hi
      have hn : exceptional l (FK D) a (Noise.cutoff k (tolerance k)) A t := by
        by_contra h
        simp only [changes,kept,ite_eq_right h,abs_zero] at hb
        exact (not_lt.mpr (show 0 ≤ tolerance k by unfold tolerance; positivity)) hb
      refine ⟨hn,?_⟩
      rw [changes,kept,ite_eq_left hn]
      exact (identify l (FK D) a b hj A t).symm
    refine ⟨S,hS,hsize,fun t hi ↦ ⟨(he t hi).1,by simpa only [(he t hi).2] using ht t hi⟩,?_⟩
    refine dimension_bound _ _ _ hd (rows D l a b A S) _
      (fun i ↦ Submodule.subset_span (Set.mem_range_self i)) (fun i ↦ (he i i.property).2) ?_
    intro i t _
    exact Finset.le_sup' (f := fun ac : ZMod (modulus k) × ZMod (modulus k) ↦
      |gap l (fun _ ↦ ac.1) (fun _ ↦ ac.2) (profile l (FK D) A (exterior a t A)) i|)
      (Finset.mem_univ (a i l,b i l))
  contradiction

noncomputable def contribution := 𝔼 A, 𝔼 s, packed D l a b A s

theorem single (hk : 1 ≤ k) :
    |signed l (FK D) a b (Noise.cutoff k (tolerance k)) - contribution D l a b| ≤
      2 * tolerance k := by
  rw [signed,contribution,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun Y _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (removed D l a b Y hk)

noncomputable def path :=
  ∑ l : Fin (count k), contribution D l (Local.stage a b l.val) (Local.stage a b (l.val+1))

theorem path_bound (hk : 1 ≤ k) :
    |total a b (FK D) (Noise.cutoff k (tolerance k)) - path D a b| ≤
      (count k:ℝ) * (2 * tolerance k) := by
  rw [total,path,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun l _ ↦ single D l _ _ hk).trans_eq (by simp)

variable {r : ℕ → ℕ} (e : LayoutAt r k)

noncomputable def target :=
  𝔼 t, path D (signalAt (native k) (publicSamples k) Parity.emptyBits)
    (signalAt (native k) (publicSamples k) (cut (internalCheck e) t))

theorem transfer (hk : 1 ≤ k) :
    |residual (native k) (publicSamples k) (fresh k) D e (Noise.cutoff k (tolerance k)) -
      target D e| ≤ (count k:ℝ) * (2 * tolerance k) := by
  rw [residual,target,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ path_bound D _ _ hk)

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k) (E : ∀ k, LayoutAt r k)

theorem approximation (hl : Hard r) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        |target (D k) (E k)|))) := by
  have hm : negligible (fun k ↦ ENNReal.ofReal ((count k:ℝ) * (2 * tolerance k))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul
      (negligible_ofReal_add slack_decay slack_decay) rowPolynomial)
    intro k
    rw [rowPolynomial_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      two_mul]
    exact le_rfl
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (Noise.sharp hl D hd E) hm)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  apply ENNReal.ofReal_le_ofReal
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl
    ((abs_abs_sub_abs_le _ _).trans (transfer (D k) (E k) hk)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.Packing
