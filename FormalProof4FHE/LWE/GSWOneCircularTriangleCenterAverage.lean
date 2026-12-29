import FormalProof4FHE.LWE.GSWOneCircularFiberChargeSecurity

/-! # Conditional concentration of the stored compiler on recycled tables -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleCenter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)

open NativeBias (uniform_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Recycle (encode mix pack)
open NativeResize (merge liftTest loadBatch ready)
open NativeTriangle (low place move test down_merge down_real split_table split_masks)

/-! ## Keeping the absolute error inside the average over the source table -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "C" => Recycle.Coins r m

noncomputable def yes (X : ProbComp Bool) : ℝ := Pr[= true | X].toReal

theorem complement (X : ProbComp Bool) : yes (Bool.not <$> X) = 1 - yes X := by
  have hh (b : Bool) : yes (pure (!b)) = 1 - yes (pure b) := by
    cases b <;> simp [yes]
  change Pr[= true | Bool.not <$> X].toReal = _
  rw [map_eq_bind_pure_comp,PartialSearch.event]
  change (expectation X fun b ↦ yes (pure (!b))) = _
  simp only [hh,SquaredBias.expectation_sub,expectation_const]
  have hx : (expectation X fun b ↦ yes (pure b)) = yes X := by
    unfold yes
    rw [← PartialSearch.event,bind_pure]
  rw [hx]

theorem mixed {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [SampleableType G] (K : Recycle.Table G r → Recycle.Table G m → ProbComp Bool) :
    (𝔼 A, |(𝔼 c : C, yes (K A (mix A c))) - 𝔼 Y, yes (K A Y)|) ≤
      Recycle.cost r m (Fintype.card G) := by
  let f (A : Recycle.Table G r) := (𝔼 c : C, yes (K A (mix A c))) - 𝔼 Y, yes (K A Y)
  let J (A : Recycle.Table G r) (Y) := if 0 ≤ f A then K A Y else Bool.not <$> K A Y
  have he (A) : |f A| = (𝔼 c : C, yes (J A (mix A c))) - 𝔼 Y, yes (J A Y) := by
    by_cases h : 0 ≤ f A
    · rw [abs_of_nonneg h]
      simp only [J,ite_eq_left h]
      rfl
    rw [abs_of_neg (lt_of_not_ge h)]
    simp only [J,ite_eq_right h,complement,Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty,f]
    ring
  change (𝔼 A, |f A|) ≤ _
  simp_rw [he]
  rw [Finset.expect_sub_distrib]
  exact (le_abs_self _).trans (NativeTriangle.mixed J)

end

/-! ## Uniform tables concentrate at the ideal acceptance probability -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "Source" => BatchTranscript (ZMod p) n r
local notation "Base" => BatchTranscript (ZMod v) n r
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "col" => Recycle.Col v n
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Shift" => BatchTranscript (ZMod p) n r → BatchTranscript (ZMod q) n m

theorem same_seed (hq : q = u*v) (χ : ProbComp Q) (F : Reader)
    (Z : Base → Raw) :
    (𝔼 L : Base, |yes (liftTest u χ (move F (Z L)) L) - score ($ᵗ Raw) F|) ≤
      Recycle.cost r m (Fintype.card col) := by
  let K := fun (A : Recycle.Table col r) (Y : Recycle.Table col m) ↦
    loadBatch u χ (move F (Z (pack A))) (pack Y)
  have hi (A : Recycle.Table col r) :
      (𝔼 Y, yes (K A Y)) = score ($ᵗ Raw) F := by
    rw [← NativeTriangle.move_uniform F (Z (pack A)),← NativeResize.lift_fair hq χ]
    exact Fintype.expect_equiv pack _ _ fun _ ↦ rfl
  have hh := mixed K
  simp_rw [hi] at hh
  rw [← Fintype.expect_equiv pack
    (fun A ↦ |yes (liftTest u χ (move F (Z (pack A))) (pack A)) - score ($ᵗ Raw) F|)
    _ (fun _ ↦ rfl)]
  simpa only [K,Recycle.pack_mix,yes,liftTest,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] using hh

theorem uniform (hp : p = v*h) (hq : q = u*v) (χ : ProbComp Q) (Z : Shift) (F : Reader) :
    (𝔼 X : Source, |yes (test u v χ Z F X) - score ($ᵗ Raw) F|) ≤
      Recycle.cost r m (Fintype.card col) := by
  rw [split_table hp]
  apply Finset.expect_le Finset.univ_nonempty
  intro Y _
  simp only [NativeTriangle.test,down_merge hp]
  exact same_seed hq χ F (fun L ↦ Z (merge p L Y))

end

/-! ## Conditional absolute error for the reused masks -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "V" => ZMod v
local notation "Vec" => Recycle.Vec v n
local notation "SmallMask" => Recycle.Table (Recycle.Vec v n) r
local notation "InputMask" => Recycle.Table (Recycle.Vec p n) r
local notation "InputBody" => Fin r → ZMod p
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Shift" => BatchTranscript (ZMod p) n r → BatchTranscript (ZMod q) n m
local notation "mag" => LatticeCrypto.centeredRepr
local notation "W" => UniformInterval.sample q

theorem secret_seed (hq : q = u*v) (R t : ℕ) (F : Reader)
    (Z : SmallMask → Raw) (s : Bits n) (f : Fin r → V)
    (B : ℕ) (hf : ∀ j, (mag (f j)).natAbs ≤ B) :
    (𝔼 A : SmallMask, |yes (liftTest u (W R t) (move F (Z A))
      (encode (binaryEmbed s) A f)) -
      score (Tangent.Twin.fixed (W R t) m s) (move F (Z A))|) ≤
      Reduction.loss m R t (NativeResize.movement n r u B) +
        Recycle.cost r m (Fintype.card Vec) := by
  let K := fun (A : SmallMask) ↦ ready (v := v) u (W R t) (move F (Z A)) s
  have hh := mixed K
  simp only [K,yes,NativeResize.lifted_mask hq] at hh
  refine le_trans ?_ (add_le_add (le_refl _) hh)
  conv_rhs =>
    lhs
    rw [← Finset.expect_const (ι := SmallMask) Finset.univ_nonempty
      (Reduction.loss m R t (NativeResize.movement n r u B))]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ ↦ (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  rw [yes,liftTest]
  simp only [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact uniform_average _ _ (NativeResize.compare_at hq R t (move F (Z A)) s A f B hf)

theorem real (hp : p = v*h) (hq : q = u*v) (R t : ℕ) (Z : Shift) (F : Reader)
    (s : Bits n) (f : InputBody) (B : ℕ) (hf : ∀ j, (mag (low hp (f j))).natAbs ≤ B) :
    (𝔼 A : InputMask, |yes (test u v (W R t) Z F (encode (binaryEmbed s) A f)) -
      score (Tangent.Twin.fixed (W R t) m s) (move F (Z (encode (binaryEmbed s) A f)))|) ≤
      Reduction.loss m R t (NativeResize.movement n r u B) +
        Recycle.cost r m (Fintype.card Vec) := by
  rw [split_masks hp]
  apply Finset.expect_le Finset.univ_nonempty
  intro X _
  simp only [NativeTriangle.test,down_real hp]
  exact secret_seed hq R t F (fun L ↦ Z (encode (binaryEmbed s) (place p L X) f)) s
    (low hp ∘ f) B hf

end

end FormalProof4FHE.LWE.GSWOneCircular.TriangleCenter
