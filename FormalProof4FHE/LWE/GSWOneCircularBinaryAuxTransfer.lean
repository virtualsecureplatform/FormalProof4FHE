import FormalProof4FHE.LWE.GSWOneCircularBinaryAuxProjection

/-! # Uniform replacement before choosing any secret distribution -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BinaryAux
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

open NativeLift (atLow work inspect)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeHints (translated)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => atRoot k
local notation "U" => padding k
local notation "B" => radius (atRoot k)
local notation "V" => modulus (atRoot k)
local notation "W" => width k
local notation "w" => width (atRoot k)
local notation "ok" => atRoot k ≤ k
local notation "Inputs" => batch (modulus k) (dimension k) (count k) (width k)
local notation "Ks" => Bits (dimension k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) (dimension k) (count k) → Bool

theorem finite {d : ℕ} {P : Polynomial ℕ} (hk : ok) {F : Test}
    (hf : Builds Inputs {F} (P.eval k)) {δ : ℝ} (he : 0 ≤ δ)
    (hd : SmallCost V d M w (work N d M w W (P.eval k)) (medium J) δ) (s : Ks) :
    |NativeSpread.fixed (fresh k) F (binaryEmbed s) - projected U d (medium J) (fresh k) F s| ≤
      NativeLift.fee k δ := by
  have hw : W-w+w = W := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2)
  have hx : Builds (batch (modulus k) N M (W-w+w)) {F} (P.eval k) := by rwa [hw]
  have hm : SmallCost V d M w (work N d M w (W-w+w) (P.eval k)) (medium J) δ := by rwa [hw]
  have ht := compare (show U = 2^(W-w) from rfl) (show V = 2^w by unfold modulus; rfl)
    (modulus_split k hk) hx d (wideRadius k) (retries k) B (medium J)
    (NativeExtend.medium_bound J) hm s
  refine ht.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  exact mul_le_mul_of_nonneg_right (by linarith : (N:ℝ) ≤ 2 * N) he

theorem transfer (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (D : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
      ∀ (s : Bits (dimension i)) (z : HelperEntropy.Observation i),
        |score (translated i s z) D - score (compressedView i (dims (atRoot i)) s z) D| ≤ ε i := by
  obtain ⟨δ,hδ,hs,h⟩ := NativeLift.binary_cost dims hd hl (queryPoly P)
  refine ⟨_,NativeLift.fee_small hs,?_⟩
  filter_upwards [h,smaller] with i hi hk
  intro D hD s z
  obtain ⟨f,hf,hg⟩ := NativeHints.for_class D hD
    (fun _ : Unit ↦ translated i s z)
    (fun _ ↦ compressedView i (dims (atRoot i)) s z) {()}
  simp only [Finset.sum_singleton] at hg
  refine hg.trans ?_
  rw [NativeHints.read_fixed,read]
  exact finite i (P := queryPoly P) hk (NativeHints.read_gates i P f hf z) (hδ i) hi s

end

end FormalProof4FHE.LWE.GSWOneCircular.BinaryAux
