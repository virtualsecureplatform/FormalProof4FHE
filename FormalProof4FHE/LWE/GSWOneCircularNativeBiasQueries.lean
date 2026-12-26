import FormalProof4FHE.LWE.GSWOneCircularNativeBiasGap

/-! # Parity decision trees chosen after viewing a full stored batch -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBias
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open Switch.Slice (coefficient)
open Parity (walsh flipBy)
variable {n : ℕ}

/-- The test at either child can choose an entirely new subset of the bits. -/
inductive ParityTree {n : ℕ} : ℕ → (Bits n → ℝ) → Prop
  | leaf (b : ℕ) (a : ℝ) (ha : |a| ≤ 1) : ParityTree b (fun _ ↦ a)
  | query {b : ℕ} (z : Bits n) {f g : Bits n → ℝ} (hf : ParityTree b f)
      (hg : ParityTree b g) :
      ParityTree (b+1) (fun s ↦ if walsh z s = 1 then f s else g s)
  | random {b : ℕ} {I : Type} [Fintype I] (μ : ProbComp I)
      (f : I → Bits n → ℝ) (hf : ∀ i, ParityTree b (f i)) :
      ParityTree b (fun s ↦ BoundedMoment.expectation μ (fun i ↦ f i s))

theorem query_norm {b : ℕ} {f : Bits n → ℝ} (h : ParityTree b f) : normOne f ≤ 2^b := by
  induction h with
  | leaf b a ha =>
    rw [constant_norm]
    exact ha.trans (one_le_pow₀ (by norm_num))
  | @query b z f g _ _ hf hg =>
    have he : (fun s ↦ if walsh z s = 1 then f s else g s) = fun s ↦
        (if walsh z s = 1 then f s else 0) + (if walsh z s = -1 then g s else 0) := by
      funext s
      rcases Parity.unit z s with h|h <;> simp [h]
    rw [he,pow_succ,mul_two]
    exact (add_norm _ _).trans (add_le_add ((restrict_norm f z 1 (.inl rfl)).trans hf)
      ((restrict_norm g z (-1) (.inr rfl)).trans hg))
  | random μ f _ ih =>
    exact (mixture_norm μ f).trans
      ((Span.mono_E μ ih).trans_eq (BoundedMoment.expectation_const _ _))

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)

local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k
open NativeProtocol (atMessage orbit disclosed disclosed_le Efficient undo)
open Tangent.Clique (guessAt)

def QueryBounded (E : Observers) := ∀ X, ParityTree (allowance k) (orbitBits k E X)

theorem queries_spectral (E : Observers) (h : QueryBounded k E) : Spectral k E :=
  fun X ↦ query_norm (h X)

theorem queries_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (he : ∀ i, Efficient i (E i) (P.eval i)) (h : ∀ᶠ i in atTop, QueryBounded i (E i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (E i))) :=
  disclosure_secure hl P E he (h.mono (fun i hi ↦ queries_spectral i _ hi))

theorem queries_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, QueryBounded i (undo i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) :=
  original_secure hl P d hd (h.mono (fun i hi ↦ queries_spectral i _ hi))

end FormalProof4FHE.LWE.GSWOneCircular.NativeBias
