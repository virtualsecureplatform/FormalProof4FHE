import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitFixed

/-! # Recovery at densely populated records in the compressed experiment -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective (joinBody)
attribute [local instance] response_dim
local notation "allCols" => (fun _ : Fin M ↦ true)
variable (f : Guess k)

def base (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) :=
  save (embedRows k C * H + E,liftRecord k u ᵥ* H + e)

noncomputable def integrate (g : Seed k → (Record k → View k) → ℝ) :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦ g C (base k H C E e)

noncomputable def clusters := integrate k (dense k f)

set_option maxHeartbeats 800000 in
theorem packed_eq : packedRate k (aligned k f) = integrate k (hit k f) := by
  have he (A B : AType) : Disclosure.Selective.mix k allCols A B = A := by ext; simp [Disclosure.Selective.mix]
  have hb (a b : Body k) : joinBody k allCols a b = a := by ext; simp [joinBody]
  simp only [packedRate,compressed,he,hb,Affine.Lossy.check,PartialSearch.event,
    probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,
    true_eq_decide_iff,strip_save,expectation_const,counts_eq]
  unfold integrate
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext C
  apply congrArg (expectation _)
  funext E
  rw [swap secrets]
  simp only [hit,marked,base]
  apply congrArg (expectation _)
  funext e
  apply congrArg (expectation _)
  funext s
  congr 1

theorem integrate_mono {g h : Seed k → (Record k → View k) → ℝ}
    (hle : ∀ C X, g C X ≤ h C X) : integrate k g ≤ integrate k h := by
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  exact hle _ _

theorem cluster_bound (hk : 31 ≤ k) :
    |packedRate k (aligned k f) - clusters k f| ≤ (1/2:ℝ)^k := by
  rw [packed_eq,clusters,abs_of_nonneg (sub_nonneg.mpr (integrate_mono k (dense_le k f))),
    sub_le_iff_le_add']
  have h := integrate_mono k (g := hit k f) (h := fun C X ↦ dense k f C X + (1/2:ℝ)^k)
    (fun C X ↦ hit_bound k f C X hk)
  simpa only [integrate,expectation_add,expectation_const] using h

theorem cluster_transfer (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal |wins j (F j) - clusters j (F j)|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (transfer hl B F hf)
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 31] with j hj
  exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ (packedRate j (aligned j (F j))) _).trans
    (add_le_add le_rfl (cluster_bound j _ hj)))

theorem circular_iff_clusters (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (clusters j (F j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro hw B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (cluster_transfer hl B F hf) (hw B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (cluster_transfer hl B F hf) (h B F hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
