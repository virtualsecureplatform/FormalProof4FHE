import FormalProof4FHE.LWE.GSWOneCircularNativeLabelRare

/-! # Statistical comparison at each fixed encryption secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLabel
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

section

variable {q n d r : ℕ} [NeZero q]
local notation "V" => Fin d → ZMod q
local notation "S" => Fin n → ZMod q
local notation "P" => Matrix (Fin n) (Fin d) (ZMod q)
local notation "Mask" => Matrix (Fin n) (Fin r) (ZMod q)
local notation "Fn" => Matrix (Fin n) (Fin r) (ZMod q) → (Fin r → ZMod q) → ℝ
local notation "MapZ" => Matrix (Fin n) (Fin r) (ZMod q) → (Fin d → ZMod q) → Fin d → ZMod q
open Triangle.FreeMask.Extract.Row (adjacent)
open NativeOffset (Apart part part_same part_nonneg perturbed independent collect split_independent)

theorem mass_average (s : S) (f : (V) → ℝ) :
    (∑ X : Mask, ∑ z, mass s X z * f z) = 𝔼 C : P, f (s ᵥ* C) := by
  simp only [mass,part,Finset.expect_mul,← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun C _ ↦ ?_
  simp [ite_and,ite_mul]

theorem translated (s : S) (u : S) (hu : s ⬝ᵥ u = 1) (f : (V) → ℝ) :
    (𝔼 C : P, f (s ᵥ* C)) = 𝔼 v, f v := by
  have he (v : V) : (𝔼 C : P, f (s ᵥ* C + v)) = 𝔼 C : P, f (s ᵥ* C) := by
    apply Fintype.expect_equiv (Equiv.addRight (vecMulVec u v))
    intro C
    simp [vecMul_add,vecMul_vecMulVec,hu]
  have hC (C : P) : (𝔼 v, f (s ᵥ* C + v)) = 𝔼 v, f v :=
    Fintype.expect_equiv (Equiv.addLeft (s ᵥ* C)) _ _ fun _ ↦ rfl
  have hh := Finset.expect_comm (Finset.univ : Finset (P)) (Finset.univ : Finset (V))
    (fun C v ↦ f (s ᵥ* C + v))
  simpa only [he,hC,Finset.expect_const Finset.univ_nonempty] using hh.symm

theorem actual_rate (hq : ∃ j, q = 2^j) (s : Bits n) :
    (𝔼 C : P, indicator (Unusual (binaryEmbed s ᵥ* C))) ≤ d * (2 * (1/2:ℝ)^d) := by
  by_cases hs : ∃ j, s j = true
  · obtain ⟨j,hj⟩ := hs
    have he : (binaryEmbed s : S) ⬝ᵥ Pi.single j 1 = 1 := by
      simp [dotProduct_single,binaryEmbed,hj]
    exact (translated (binaryEmbed s) _ he
      (fun z : V ↦ indicator (Unusual z))).le.trans (unusual_bound hq)
  push Not at hs
  have hz : (binaryEmbed s : S) = 0 := by funext i; simp [binaryEmbed,hs i]
  simp only [hz,zero_vecMul,Unusual,ne_eq,not_true_eq_false,false_and,indicator,
    ite_false,Finset.expect_const Finset.univ_nonempty]
  positivity

noncomputable def error (j : ℕ) := (j + 1 : ℝ) * (2 * (1/2:ℝ)^j)

theorem comparison (hq : ∃ j, q = 2^j) (hd : 0 < d) (s : Bits n) (F : Fn)
    (hf : ∀ X y, F X y ∈ Set.Icc (0:ℝ) 1) (L : MapZ) (hl : Good L) :
    |perturbed (binaryEmbed s) F L - independent (d := d) F| ≤ error d := by
  rw [← collect,← split_independent (d := d) (binaryEmbed s) F,← Finset.sum_sub_distrib]
  have he := mass_average (r := r) (binaryEmbed s)
    (fun z : V ↦ indicator (Unusual z) + 2 * (1/2:ℝ)^d)
  have hb : (𝔼 C : P, (indicator (Unusual (binaryEmbed s ᵥ* C)) + 2 * (1/2:ℝ)^d)) ≤
      error d := by
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,error,
      add_mul,one_mul]
    exact add_le_add (actual_rate hq s) le_rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (he.le.trans hb))
  apply Finset.sum_le_sum
  intro X _
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun z _ ↦ part_gap hq hd _ F hf L hl X z)

end

/-! ## Acceptance at a fixed encryption secret -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "D" => dimension (atRoot k)

local notation "im" => HelperEntropy.Image k
local notation "M₀" => count (atRoot k)+count (atRoot k)

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
open NativeOrbit (actual contrast key reference responseDiff Secure Views Near)
open HelperEntropy (modulus_split)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "rootIndex" => atRoot k
local notation "Short" => Fin (M₀) → ZMod (modulus (atRoot k))
local notation "Middle" => Matrix (Fin N) (Fin (M₀)) (ZMod (modulus (atRoot k)))
local notation "LabelMap" => Bits (dimension k) → (Middle) → im → im
open NativeOffset (Apart perturbed independent Positions genuine sample loose finish independentKey)
open NativeOrbit (Close as_expectation)
local notation "slot" => Fin (dimension (atRoot k))

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Mini.Remix (index_negligible)
open NativePivot (swap low)

theorem good_move (j : slot) (z : im) (h : ¬ Unusual z) : Apart z (NativeOffset.move k j z) := by
  rw [NativeOffset.move_unit]
  obtain ⟨i,hi⟩ := usual z h j
  rcases hi with hz|⟨hne,hu⟩
  · refine ⟨_,?_,NativeOffset.unitAt_self k j _⟩
    rw [hz,zero_dotProduct]
  apply apart_of_unit _ _ _ (tangent_zero i j z (Or.inr hu))
  rw [tangent_dot]
  cases NativePivot.low rootIndex (z j) <;> simp [NativeOffset.unitAt,hne]

theorem good_bit (a : Positions) (s : Ks) : Good (NativeOffset.change k (a k) s) :=
  fun _ z h ↦ good_move k _ z h

noncomputable def reading (hk : rootIndex ≤ k) (d : offer) (s : Ks) (X : Middle) (y : Short) :=
  expectation (finish k hk X y) fun W₀ ↦ Sketch.accept (d (save (W₀ + mark s)))

theorem reading_range (hk : rootIndex ≤ k) (d : offer) (s : Ks) (X : Middle) (y : Short) :
    reading k hk d s X y ∈ Set.Icc (0:ℝ) 1 := by
  unfold reading
  constructor
  · exact (expectation_const _ 0).symm.le.trans
      (Span.mono_E _ fun _ ↦ ENNReal.toReal_nonneg)
  exact (Span.mono_E _ fun _ ↦ ENNReal.toReal_mono ENNReal.one_ne_top
    probOutput_le_one).trans_eq (expectation_const _ _)

theorem sample_score (hk : rootIndex ≤ k) (d : offer) (s : Ks) (L : LabelMap) :
    score (sample k hk L s) d =
      perturbed (binaryEmbed s) (reading k hk d s) (L s) := by
  simp only [as_expectation,sample,SquaredBias.expectation_bind_nested,expectation_pure,perturbed,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,reading]

theorem loose_score (hk : rootIndex ≤ k) (d : offer) (s : Ks) :
    score (loose k hk s) d =
      independent (d := D) (reading k hk d s) := by
  simp only [as_expectation,loose,SquaredBias.expectation_bind_nested,expectation_pure,independent,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,reading]

theorem statistical (hk : rootIndex ≤ k) (d : offer) (s : Ks) (L : LabelMap) (h : Good (L s)) :
    |score (sample k hk L s) d - score (loose k hk s) d| ≤ error D := by
  rw [sample_score,loose_score]
  have hq : ∃ j, modulus rootIndex = 2^j := ⟨width rootIndex,by unfold modulus; rfl⟩
  have hd : 0 < D := by rw [dim_formula]; positivity
  exact comparison hq hd _ _ (reading_range k hk d s) _ h

theorem error_small :
    negligible (fun i ↦ ENNReal.ofReal (error (dimension (atRoot i)))) := by
  apply index_negligible (f := fun j ↦ ENNReal.ofReal (error (dimension j)))
  have h := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_le ?_ (scaled (size + 1) (negligible_ofReal_add h h))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one,
    ← two_mul,error]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [dim_formula]
  exact (Nat.le_succ i).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLabel
