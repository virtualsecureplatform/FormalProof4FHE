import FormalProof4FHE.LWE.GSWOneCircularResponseLabelPivot

/-! # Adaptive groups and nonlinear labels at each fixed response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseLabel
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
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (Chart rotated move reorder act localGap Ready penalty)
open OrderLabel (visible tail order markAt)
open NativeFixedBody (patch setBody)
open SecretCube (release tags piece)

/-! ## Averaging the exceptional responses under the uniform law -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "gapOf" => advantage (native k) N (publicSamples k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))

local notation "loss" => u * ((1:ℝ)/q)

theorem point (P : Polynomial ℕ)
    (hp : RowSwap.Price k u ((queryPoly (NativeFixedBody.budget P)).eval k) (2*b^2) δ)
    (hδ : 0 ≤ δ) (D : offer) (hd : Mixture S D (P.eval k))
    (v : Body) (hc : Reads k L b v D) :
    (𝔼 s, gap k s (fixAt k s v D)) ≤ (δ + loss) + (δ + loss) + u * (1/2:ℝ)^l := by
  have h (s : Ks) : gap k s (fixAt k s v D) ≤
      (δ + loss) + (δ + loss) + penalty (tail L) s := by
    by_cases hs : Ready (tail L) s
    · obtain ⟨E,hE,hR,hg⟩ := eligible k L P D hd s hs v hc
      rw [hg]
      exact le_add_of_le_of_nonneg
        (OrderLabel.conditional k L (NativeFixedBody.budget P) hp hδ E hE hR s hs)
        (SecretCube.penalty_nonneg _ _)
    refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (SecretCube.penalty_one _ _ hs))
    have ha := NativeParity.run_range (fresh k) s (mark s) (rawTest (fixAt k s v D))
    have hb := NativeParity.run_range (fresh k) s 0 (rawTest (fixAt k s v D))
    exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [hb.2,ha.1]⟩
  refine (Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ h s)).trans_eq ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,SecretCube.mean_penalty]

def Covered (u l b : ℕ) (D : offer) (v : Body) :=
  ∃ T : Fin u × Fin (l+1) × Bool ↪ Fin N, Reads k T b v D

noncomputable def miss (u l b : ℕ) (D : offer) : ℝ :=
  𝔼 v, if Covered k u l b D v then (0:ℝ) else 1

theorem finite (P : Polynomial ℕ)
    (hp : RowSwap.Price k u ((queryPoly (NativeFixedBody.budget P)).eval k) (2*b^2) δ)
    (hδ : 0 ≤ δ) (D : offer) (hd : Mixture S D (P.eval k)) :
    gapOf D ≤ (δ + loss) + (δ + loss) + u * (1/2:ℝ)^l + miss k u l b D := by
  have h (v : Body) : (𝔼 s, gap k s (fixAt k s v D)) ≤
      (δ + loss) + (δ + loss) + u * (1/2:ℝ)^l + if Covered k u l b D v then 0 else 1 := by
    split
    next hh =>
      obtain ⟨T,hT⟩ := hh
      rw [add_zero]
      exact point k T P hp hδ D hd v hT
    apply le_add_of_nonneg_of_le (by positivity)
    apply Finset.expect_le Finset.univ_nonempty
    intro s _
    have ha := NativeParity.run_range (fresh k) s (mark s) (rawTest (fixAt k s v D))
    have hb := NativeParity.run_range (fresh k) s 0 (rawTest (fixAt k s v D))
    exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [hb.2,ha.1]⟩
  refine (NativeParity.advantage_le k D).trans ?_
  refine (Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ integrate k s D)).trans ?_
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect (s := Finset.univ) (fun v _ ↦ h v)).trans_eq ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  rfl

end

/-! ## Choosing all labels and mask groups as functions of the full response vector -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : negligible (fun i ↦ ENNReal.ofReal (miss i (d (atRoot i)) i (J.eval i) (D i)))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,h⟩ := RowSwap.price d hd hl (queryPoly (NativeFixedBody.budget P))
    (2*J^2)
  have ht : negligible (fun i ↦ ENNReal.ofReal ((d (atRoot i):ℝ) * (1/2:ℝ)^i)) := by
    refine negligible_of_eventuallyLE ?_ (scaled size DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [smaller] with i hi
    apply ENNReal.ofReal_le_ofReal
    rw [size_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (hd _).trans (by rw [dim_formula,dim_formula]; gcongr)
  have hq : negligible (fun i ↦ ENNReal.ofReal ((d (atRoot i):ℝ) * ((1:ℝ)/modulus i))) := by
    refine negligible_of_le ?_ ht
    intro i
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi : i ≤ (i+1)^2 := by nlinarith
    simp only [modulus,scale,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hi)
  have hw := negligible_ofReal_add hε hq
  have ht' := negligible_ofReal_add (negligible_ofReal_add hw hw) ht
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht' hc)
  filter_upwards [h] with i hi
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat] at hi
  exact ENNReal.ofReal_le_ofReal (finite i P hi.2 hi.1 (D i) (he i))

theorem adaptive (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∀ v, Covered i (d (atRoot i)) i (J.eval i) (D i) v) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine original d hd hl P J D he ?_
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hc] with i hi
  simp [miss,hi]

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseLabel
