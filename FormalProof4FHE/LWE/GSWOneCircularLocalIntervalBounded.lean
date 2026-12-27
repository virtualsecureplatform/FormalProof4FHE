import FormalProof4FHE.LWE.GSWOneCircularIntervalGridSecurity

/-! # Interval lifting with smaller classes of secret coordinates -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalInterval
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)

/-! ## A class of secrets on part of a larger key -/

section

variable (t k : ℕ) {n d : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => idx t k
local notation "U" => (2^(width k - width (idx t k)) : ℕ)
local notation "B" => radius (idx t k)
local notation "V" => modulus (idx t k)
local notation "W" => width k
local notation "w" => width (idx t k)
local notation "ok" => idx t k ≤ k
local notation "Inputs" => batch (modulus k) n (count k) (width k)
local notation "K" => Bits n
local notation "Test" => BatchTranscript (ZMod (modulus k)) n (count k) → Bool
local notation "χ" => IntervalCover.noise k

theorem move_bound (hn : n ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    Reduction.loss M (radiusAt k) (retries k) (U+n*U) +
        (2*n*δ + Reduction.loss M (radiusAt k) (retries k) (U*(B+n*B))) ≤
      fee t k δ := by
  unfold fee toll IntervalLift.first IntervalLift.second Reduction.loss
  gcongr

theorem gate_bound (hn : n ≤ N) (p : ℕ) :
    work n d M w W p ≤ work N d M w W p := by
  unfold work Affine.Lossy.Gates.dotCost
  gcongr

theorem finite (hn : n ≤ N) {I : Type} [Fintype I] [Nonempty I] (X : I → K)
    {P : Polynomial ℕ} (hk : ok) {F : Test} (hf : Builds Inputs {F} (P.eval k))
    {δ : ℝ} (he : 0 ≤ δ)
    (hd : SmallCost V d M w (work N d M w W (P.eval k)) (medium J) δ) :
    (𝔼 i, NativeSpread.cost χ F (binaryEmbed (X i))) ≤ fee t k δ + NativeSpread.charge X d δ := by
  have hw : W-w+w = W := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2)
  have hx : Builds (batch (modulus k) n M (W-w+w)) {F} (P.eval k) := by rwa [hw]
  have hm : SmallCost V d M w (work n d M w (W-w+w) (P.eval k)) (medium J) δ := by
    rw [hw]
    exact fun G hG ↦ hd G (hG.budget (gate_bound t k hn _))
  have ht := NativeLift.finite X (show U = 2^(W-w) from rfl)
    (show V = 2^w by unfold modulus; rfl) (split_modulus t k hk) hx d
    (radiusAt k) (retries k) B (medium J) (NativeExtend.medium_bound J) he hm
  rw [← add_assoc] at ht
  exact ht.trans (add_le_add (move_bound t k hn he) le_rfl)

theorem price_bound {I : Type} [Fintype I] (X : I → K) (hn : n ≤ N)
    (hx : price X d ≤ Real.exp 2) (hd : NativeShort.factor n d ≤ Real.exp 1944)
    {c b : ℕ} (hc : Real.exp 1944 ≤ c) (hb : Real.exp 2 ≤ b) {δ : ℝ} (he : 0 ≤ δ) :
    NativeSpread.charge X d δ ≤ cap k c (Polynomial.C b) δ := by
  unfold NativeSpread.charge NativeLift.cap
  rw [Polynomial.eval_C]
  have hp := NativeShort.price_nn X d
  have hf := NativeShort.factor_nn n d
  have h₁ := hx.trans hb
  have h₂ := hd.trans hc
  gcongr

end

/-! ## A uniform price for a hidden batch at the ambient modulus -/

section

variable (t k : ℕ) {n d : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "Inputs" => batch (modulus k) n (count k) (width k)
local notation "K" => Bits n
local notation "Test" => BatchTranscript (ZMod (modulus k)) n (count k) → Bool
local notation "χ" => IntervalCover.noise k

local notation "Check" => BatchTranscript (ZMod (modulus k)) n (count k) → ProbComp Bool
local notation "trial" => Tangent.Twin.fixed (IntervalCover.noise k) (count k)
local notation "fair" => ($ᵗ (BatchTranscript (ZMod (modulus k)) n (count k)))

theorem pure_eq (F : Test) (s : K) :
    |score (trial s) (fun x ↦ pure (F x)) - score fair (fun x ↦ pure (F x))| =
      NativeSpread.cost χ F (binaryEmbed s) := by
  simp only [score,Tangent.Twin.fixed,bind_assoc,PartialSearch.event,Amplify.pure_flag,
    expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [NativePad.avg_prod (X := Masks (modulus k) n M)]
  rfl

theorem fix_test {I : Type} [Fintype I] (X : I → K) {F : Check} {b : ℕ}
    (hf : Mixture Inputs F b) :
    ∃ f : Test, Builds Inputs {f} b ∧
      (𝔼 i, |score (trial (X i)) F - score fair F|) ≤
        𝔼 i, NativeSpread.cost χ f (binaryEmbed (X i)) := by
  obtain ⟨f,hf,he⟩ := NativeHints.for_class F hf (fun i ↦ trial (X i))
    (fun _ ↦ fair) Finset.univ
  refine ⟨f,hf,?_⟩
  simp_rw [pure_eq k f] at he
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right he (by positivity)

def Affordable (d b : ℕ) (ε : ℝ) : Prop :=
  ∀ n ≤ N, NativeShort.factor n d ≤ Real.exp 1944 →
    ∀ (I : Type) [Fintype I] [Nonempty I] (X : I → Bits n), price X d ≤ Real.exp 2 →
      ∀ F : BatchTranscript (ZMod (modulus k)) n M → ProbComp Bool,
        Mixture (batch (modulus k) n M W) F b →
          (𝔼 i, |score (trial (X i)) F -
            score ($ᵗ (BatchTranscript (ZMod (modulus k)) n M)) F|) ≤ ε

theorem small (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Affordable i (dimension (idx (t+1) i)) (P.eval i) (ε i) := by
  obtain ⟨δ,hδ,hs,h⟩ := IntervalLift.binary_cost t dimension (fun _ ↦ le_rfl) hl P
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 1944)
  obtain ⟨b,hb⟩ := exists_nat_ge (Real.exp 2)
  refine ⟨_,negligible_ofReal_add (IntervalLift.fee_small (t+1) hs)
    (cap_small c (Polynomial.C b) hδ hs),?_⟩
  filter_upwards [h,below (t+1)] with i hi hk
  intro n hn hd I _ _ X hx F hf
  obtain ⟨f,hf',hf₀⟩ := fix_test i X hf
  exact hf₀.trans ((finite _ _ hn X (P := P) hk hf' (hδ i) hi).trans
    (add_le_add le_rfl (price_bound i X hn hx hd hc hb (hδ i))))

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalInterval
