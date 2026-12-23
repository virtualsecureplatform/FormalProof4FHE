import FormalProof4FHE.LWE.GSWOneCircularSwitchColumn
import FormalProof4FHE.LWE.GSWOneCircularReorderDiagonal
import FormalProof4FHE.LWE.GSWOneCircularMaskProtocol

/-! # A separate response matrix for each mask column, with all other masks shared -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Local
open GSWSampling Restriction Prediction Extrapolate Interaction Security
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWSelfKey

section Finite
variable {n m q : ℕ} [NeZero q] (j : Fin m)
local notation "Mat" => Masks q n m
local notation "V" => (Fin m → ZMod q)
local notation "Phase" => (Bits n → V)
local notation "E" => EuclideanSpace ℝ Mat

def splice (A B : Mat) : Mat := fun i l ↦ if l = j then B i l else A i l

def exchange : Equiv.Perm (Mat × Mat) where
  toFun x := (splice j x.1 x.2, splice j x.2 x.1)
  invFun x := (splice j x.1 x.2, splice j x.2 x.1)
  left_inv x := by
    apply Prod.ext <;> ext i l <;> by_cases h : l = j <;> simp [splice,h]
  right_inv x := by
    apply Prod.ext <;> ext i l <;> by_cases h : l = j <;> simp [splice,h]

theorem resample (f : Mat → ℝ) :
    (𝔼 A, 𝔼 B, f (splice j A B)) = 𝔼 A, f A := by
  have he := Fintype.expect_equiv (exchange (q := q) (n := n) j)
    (fun x ↦ f (splice j x.1 x.2)) (fun x ↦ f x.1) (fun _ ↦ rfl)
  simpa only [← Finset.univ_product_univ,Finset.expect_product,
    Finset.expect_const Finset.univ_nonempty] using he

variable (z w : Bits n → Fin m → ZMod q) (F : Masks q n m → (Fin m → ZMod q) → ℝ)

noncomputable def frozen (B A : Mat) : V → ℝ := F (splice j A B)

noncomputable def matrix (A B : Mat) : E :=
  WithLp.toLp 2 fun Y ↦ avg z w (frozen j F B) (splice j A Y)

theorem trace :
    (𝔼 A, 𝔼 B, matrix j z w F A B B) = scoreAt z F - scoreAt w F := by
  have he (A B : Mat) : splice j (splice j A B) B = splice j A B := by
    ext i l; by_cases h : l = j <;> simp [splice,h]
  have hx (A B : Mat) : matrix j z w F A B B = avg z w F (splice j A B) := by
    simp only [matrix,PiLp.toLp_apply,avg,change,value,frozen,he]
  simp_rw [hx]
  rw [resample]
  simp only [scoreAt,avg,change,Finset.expect_sub_distrib]

theorem moment (hj : ∀ s l, l ≠ j → z s l = w s l)
    (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 A, 𝔼 B, 𝔼 Y, (matrix j z w F A B Y)^2) ≤ 1 / (2:ℝ)^n := by
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_
  have hi : ignores j (frozen j F B) := by
    intro A C h
    apply congrArg F
    ext i l
    by_cases hl : l = j
    · simp [splice,hl]
    simp [splice,hl,h i l hl]
  exact (resample j (fun A ↦ (avg z w (frozen j F B) A)^2)).le.trans
    (energy z w _ hj hi (fun _ _ ↦ hb _ _))

noncomputable def remainder (U : Mat → Submodule ℝ E) :=
  𝔼 A, 𝔼 B, (matrix j z w F A B B - Diagonal.project (U A) (matrix j z w F A B) B)

theorem remove_of_moment
    (h : (𝔼 A, 𝔼 B, 𝔼 Y, (matrix j z w F A B Y)^2) ≤ 1 / (2:ℝ)^n)
    (U : Mat → Submodule ℝ E) {L : ℕ} (hu : (𝔼 A, (Module.finrank ℝ (U A):ℝ)) ≤ L) :
    |scoreAt z F - scoreAt w F - remainder j z w F U| ≤ Real.sqrt ((L:ℝ) / 2^n) := by
  rw [← trace j,remainder]
  simp only [Finset.expect_sub_distrib,sub_sub_cancel]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect
    (fun _ _ ↦ Finset.abs_expect_le _ _)).trans (Real.le_sqrt_of_sq_le ?_))
  refine (Diagonal.average U (matrix j z w F)).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul hu h
    (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem remove (hj : ∀ s l, l ≠ j → z s l = w s l)
    (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1)
    (U : Mat → Submodule ℝ E) {L : ℕ} (hu : (𝔼 A, (Module.finrank ℝ (U A):ℝ)) ≤ L) :
    |scoreAt z F - scoreAt w F - remainder j z w F U| ≤ Real.sqrt ((L:ℝ) / 2^n) :=
  remove_of_moment j z w F (moment j z w F hj hb) U hu

def Rank (j : Fin m) (F : Mat → V → ℝ) (L : ℕ) : Prop :=
  ∀ A : Mat, ∃ (a : Mat → Fin L → ℝ) (b : Fin L → V → ℝ),
    ∀ B x, F (splice j A B) x = ∑ i, a B i * b i x

noncomputable def rowMap (A : Mat) : (V → ℝ) →ₗ[ℝ] E where
  toFun f := WithLp.toLp 2 fun Y ↦ avg z w (fun _ ↦ f) (splice j A Y)
  map_add' f g := by
    ext Y
    simp only [PiLp.add_apply,avg,change,value,Pi.add_apply,
      ← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun _ _ ↦ ?_
    ring
  map_smul' c f := by
    ext Y
    simp only [PiLp.smul_apply,avg,change,value,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply,Finset.mul_expect,mul_sub]

omit [NeZero q] in
theorem matrix_eq (A B : Mat) :
    matrix j z w F A B = rowMap j z w A (F (splice j A B)) := by
  have he (Y : Mat) : splice j (splice j A Y) B = splice j A B := by
    ext i l; by_cases h : l = j <;> simp [splice,h]
  ext Y
  simp only [matrix,rowMap,LinearMap.coe_mk,AddHom.coe_mk,PiLp.toLp_apply,
    avg,change,value,frozen,he]

def Tail (j : Fin m) (F : Mat → V → ℝ) (L : ℕ) (δ : ℝ) : Prop :=
  ∀ z w : Phase, (∀ s l, l ≠ j → z s l = w s l) →
    ∃ U : Mat → Submodule ℝ E, (𝔼 A, (Module.finrank ℝ (U A):ℝ)) ≤ L ∧
      |remainder j z w F U| ≤ δ

theorem exact_tail {L : ℕ} (hr : Rank j F L) : Tail j F L 0 := by
  intro z w _
  choose a b he using hr
  let basis := fun (A : Mat) (i : Fin L) ↦ rowMap j z w A (b A i)
  let U := fun A ↦ Submodule.span ℝ (Set.range (basis A))
  have hu : (𝔼 A, (Module.finrank ℝ (U A):ℝ)) ≤ L := by
    refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ Nat.cast_le.mpr ?_
    simpa using! finrank_range_le_card (R := ℝ) (basis A)
  have hm (A B : Mat) : matrix j z w F A B ∈ U A := by
    have hx : F (splice j A B) = ∑ i, a A B i • b A i := by
      funext x
      simp [Finset.sum_apply,he]
    rw [matrix_eq,hx,map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul]
      exact (U A).smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hp (A B : Mat) : Diagonal.project (U A) (matrix j z w F A B) = matrix j z w F A B :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_,hm A B⟩ : U A))
  refine ⟨U,hu,?_⟩
  simp [remainder,hp]

theorem one {L : ℕ} {δ : ℝ} (hj : ∀ s l, l ≠ j → z s l = w s l)
    (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1) (hr : Tail j F L δ) :
    |scoreAt z F - scoreAt w F| ≤ Real.sqrt ((L:ℝ) / 2^n) + δ := by
  obtain ⟨U,hu,ht⟩ := hr z w hj
  exact (abs_sub_le _ (remainder j z w F U + scoreAt w F) _).trans (add_le_add
    (by rw [add_comm,← sub_sub]; exact remove j z w F hj hb U hu)
    (by rw [add_sub_cancel_right]; exact ht))

theorem bound {L : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ j, (∃ s, z s j ≠ w s j) → Tail j F L δ) :
    |scoreAt z F - scoreAt w F| ≤ (m:ℝ) * (Real.sqrt ((L:ℝ) / 2^n) + δ) := by
  classical
  let S := Finset.univ.filter (fun j ↦ ∃ s, z s j ≠ w s j)
  refine (hybrid z w F S ?_ (fun j hj x y h ↦ one j x y F h hb
    (hc j (Finset.mem_filter.mp hj).2))).trans ?_
  · intro s l hl
    by_contra h
    exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,h⟩)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show S.card ≤ m by simpa using Finset.card_le_univ S)) (by positivity)

def stage (t : ℕ) : Phase := fun s l ↦ if l.val < t then w s l else z s l

noncomputable def total (U : Fin m → Mat → Submodule ℝ E) :=
  ∑ l : Fin m, remainder l (stage z w l.val) (stage z w (l.val+1)) F (U l)

theorem telescope (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1)
    (U : Fin m → Mat → Submodule ℝ E) {L : ℕ}
    (hu : ∀ l, (𝔼 A, (Module.finrank ℝ (U l A):ℝ)) ≤ L) :
    |scoreAt z F - scoreAt w F - total z w F U| ≤ (m:ℝ) * Real.sqrt ((L:ℝ) / 2^n) := by
  let f := fun t ↦ scoreAt (stage z w t) F
  have he : (∑ l : Fin m, (f l.val - f (l.val+1))) = scoreAt z F - scoreAt w F := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Eq.trans (b := f 0 - f m) ?_ ?_
    · rw [← Finset.sum_range_sub' f m]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [dite_eq_left (Finset.mem_range.mp hi)]
    have hz : stage z w 0 = z := by funext s l; simp [stage]
    have hw : stage z w m = w := by funext s l; simp [stage]
    unfold f
    rw [hz,hw]
  rw [← he,total,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ Real.sqrt ((L:ℝ) / 2^n)) fun l _ ↦ ?_).trans_eq (by simp))
  refine remove l _ _ F ?_ hb _ (hu l)
  intro s i hi
  have : i.val ≠ l.val := fun h ↦ hi (Fin.ext h)
  simp [stage,show i.val < l.val + 1 ↔ i.val < l.val by omega]

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
  (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => Masks q n M
local notation "Body" => (Fin M → ZMod q)

def protocol (j : Fin M) (L : ℕ) : Prop :=
  ∀ A : Raw, ∃ t ≤ L, Mask.Protocol t (fun B x ↦
    (Pr[= true | liftObserver g n p D (splice j A B,x)]).toReal)

theorem smooth_rank {j : Fin M} {L : ℕ} (h : protocol g p D j L) :
    Rank j (Mask.smooth g p χ D) L := by
  intro A
  obtain ⟨t,ht,tree⟩ := h A
  obtain ⟨a,b,he⟩ := tree.expand
  let K := fun i (x : Body) ↦ ∑ r, Pr[= r | ProbComp.sampleIID M χ].toReal * b i (x+r)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨fun B ↦ Fin.addCases (a B) (fun _ ↦ 0),Fin.addCases K (fun _ _ ↦ 0),?_⟩
  intro B x
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,zero_mul,Finset.sum_const_zero,add_zero]
  unfold Mask.smooth
  rw [probOutput_bind_eq_sum_fintype,ENNReal.toReal_sum (fun _ _ ↦
    ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
  simp only [ENNReal.toReal_mul,he,Finset.mul_sum,K]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  exact mul_left_comm _ _ _

variable {d : ℕ} (e : Fin d ⊕ Fin (n-d) ≃ Fin n)

theorem bounded_block {δ : ℝ} (hd : 0 ≤ δ) {b : ℝ} (hb : Controlled g p e χ D b)
    (hc : ∀ l, internalColumn g p e l → ∀ z w : Bits n → Body,
      (∀ s i, i ≠ l → z s i = w s i) →
      |scoreAt z (Mask.smooth g p χ D) - scoreAt w (Mask.smooth g p χ D)| ≤ δ) :
    advantage g n p χ D ≤ (M:ℝ) * δ + b := by
  let c := internalCheck e
  have h := Partial.subcube Parity.emptyBits c.edges g p e χ D c.complete hb
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    ((M:ℝ) * δ),← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun t _ ↦ ?_
  rw [genuine g p D (whole n) χ]
  have he : Restriction.internal (whole n) g p =
      gamePhase Parity.emptyBits g p (whole n) := (funext (genuine_phase g p (whole n))).symm
  rw [he]
  refine sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ?_)
  rw [gapAt,gapAt,sub_sub_sub_cancel_right,score_eq,score_eq]
  classical
  let S := Finset.univ.filter (internalColumn g p e)
  refine (hybrid _ _ _ S ?_ (fun l hl ↦ hc l (Finset.mem_filter.mp hl).2)).trans ?_
  · intro s l hl
    by_contra h
    exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,changed g p e t l ⟨s,h⟩⟩)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show S.card ≤ M by simpa using Finset.card_le_univ S)) hd

theorem block_bound {L : ℕ} {δ : ℝ} (hd : 0 ≤ δ) {b : ℝ} (hb : Controlled g p e χ D b)
    (hc : ∀ l, internalColumn g p e l → Tail l (Mask.smooth g p χ D) L δ) :
    advantage g n p χ D ≤ (M:ℝ) * (Real.sqrt ((L:ℝ) / 2^n) + δ) + b := by
  refine bounded_block g p χ D e (by positivity) hb ?_
  intro l hl z w hj
  refine one _ _ _ _ hj ?_ (hc l hl)
  intro A x
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  change _ ≤ (1:ℝ≥0∞).toReal
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

local notation "Spaces" => (Bits d → Fin M → Raw → Submodule ℝ (EuclideanSpace ℝ Raw))

noncomputable def residual (U : Spaces) :=
  𝔼 t, total (signalAt g p Parity.emptyBits) (signalAt g p (cut (internalCheck e) t))
    (Mask.smooth g p χ D) (U t)

theorem comparison {L : ℕ} {b : ℝ} (hb : Controlled g p e χ D b)
    (U : Spaces) (hu : ∀ t l, (𝔼 A, (Module.finrank ℝ (U t l A):ℝ)) ≤ L) :
    abs (advantage g n p χ D - |residual g p χ D e U|) ≤
      (M:ℝ) * Real.sqrt ((L:ℝ) / 2^n) + b := by
  let c := internalCheck e
  have h := Partial.subcube Parity.emptyBits c.edges g p e χ D c.complete hb
  rw [genuine g p D (whole n) χ]
  have he : Restriction.internal (whole n) g p =
      gamePhase Parity.emptyBits g p (whole n) := (funext (genuine_phase g p (whole n))).symm
  rw [he]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  unfold residual
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    (gapAt _ _ _ _ _ _),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (add_le_add le_rfl h))
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    ((M:ℝ) * Real.sqrt ((L:ℝ) / 2^n)),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ ↦ ?_
  let y := gapAt g p D (whole n) χ (gamePhase (cut c t) g p (whole n))
  refine (abs_sub_le _ (y + total (signalAt g p Parity.emptyBits) (signalAt g p (cut c t)) (Mask.smooth g p χ D) (U t)) _).trans (add_le_add ?_
    (by rw [add_sub_cancel_right]; exact le_rfl))
  rw [← sub_sub]
  unfold y
  rw [gapAt,gapAt,sub_sub_sub_cancel_right,score_eq,score_eq]
  apply telescope _ _ _ _ _ (hu t)
  intro A x
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  change _ ≤ (1:ℝ≥0∞).toReal
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

end Finite

theorem security {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (hn : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (hc : ∀ᶠ k in Filter.atTop, ∃ u : LayoutAt r k, ∀ l : Fin (count k),
      internalColumn (native k) (publicSamples k) u l →
        Tail l (Mask.smooth (native k) (publicSamples k) (fresh k) (D k))
          (Fintype.card (Label k)) (δ k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  have hm : negligible (fun k ↦ ENNReal.ofReal ((count k:ℝ) * δ k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hn rowPolynomial)
    intro k
    rw [rowPolynomial_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add negligible_loss hm) hb)
  filter_upwards [hc] with k hk
  obtain ⟨u,h⟩ := hk
  apply ENNReal.ofReal_le_ofReal
  rw [loss,← mul_add]
  refine block_bound _ _ _ _ u (hδ k) ?_ h
  intro x T
  exact hu k _ (hd k) u (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

theorem interactive {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (hc : ∀ᶠ k in Filter.atTop, ∃ u : LayoutAt r k, ∀ l : Fin (count k),
      internalColumn (native k) (publicSamples k) u l →
        protocol (native k) (publicSamples k) (D k) l (Fintype.card (Label k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  refine security hl D hd (fun _ ↦ 0) (fun _ ↦ le_rfl) (by simp only [ENNReal.ofReal_zero]; exact negligible_zero) ?_
  filter_upwards [hc] with k hk
  obtain ⟨u,h⟩ := hk
  exact ⟨u,fun l hl ↦ exact_tail _ _ (smooth_rank _ _ _ _ (h l hl))⟩

abbrev PerColumn (r : ℕ → ℕ) (k : ℕ) :=
  Bits (r k) → Fin (count k) → Masks (modulus k) (dimension k) (count k) →
    Submodule ℝ (EuclideanSpace ℝ (Masks (modulus k) (dimension k) (count k)))

theorem circular_iff {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P) (e : ∀ k, LayoutAt r k)
    (U : ∀ k, PerColumn r k)
    (hu : ∀ᶠ k in Filter.atTop, ∀ t l,
      (𝔼 A, (Module.finrank ℝ (U k t l A):ℝ)) ≤ Fintype.card (Label k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |residual (native k) (publicSamples k) (fresh k) (D k) (e k) (U k)|) := by
  obtain ⟨b,hb,h⟩ := uniform_menu P 1 hl
  have he : negligible (fun k ↦ ENNReal.ofReal
      (abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        |residual (native k) (publicSamples k) (fresh k) (D k) (e k) (U k)|))) := by
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add negligible_loss hb)
    filter_upwards [hu] with k hk
    apply ENNReal.ofReal_le_ofReal
    refine comparison _ _ _ _ _ ?_ _ hk
    intro x T
    exact h k _ (hd k) (e k) (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)
  constructor
  · intro hx
    refine negligible_of_le ?_ (negligible_ofReal_add he hx)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro hx
    refine negligible_of_le ?_ (negligible_ofReal_add he hx)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Local
