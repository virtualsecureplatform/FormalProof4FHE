import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAdaptMove

/-! # Reindexing trial inputs and output wires without additional gates -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Rounded.Adaptive

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Active" => {j : Edge k // live k l j}
local notation "Perm" => Equiv.Perm (Fin (dimension l))


theorem rewire (σ : Perm) {f : Batch l → Bool} {a : ℕ} (hf : Builds raw {f} a) :
    Builds raw {f ∘ Pair.act σ} a := by
  have hr : Builds raw (pull (Pair.act σ) raw) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,d⟩,rfl⟩,rfl⟩
    exact ⟨(i.map σ,j,d),by cases i <;> rfl⟩
  simpa only [pull,Set.image_singleton,zero_add] using hr.series (hf.subst (Pair.act σ))

theorem cheap (h : Room) (σ : Perm) {f : Trial k l} {a : ℕ} (hf : Cheap k f a) :
    Cheap k (reroute k h σ f) a := by
  refine ⟨rewire σ hf.1,?_⟩
  rintro g (rfl|⟨i,rfl⟩) d
  · exact rewire σ (hf.2 Prod.snd (.inl rfl) d)
  exact rewire σ (hf.2 (fun y ↦ y.1 (back k h σ i)) (.inr ⟨_,rfl⟩) d)

theorem labels (h : Room) (σ : Perm) {f : Trial k l} (hf : readsLabels k f) :
    readsLabels k (reroute k h σ f) := by
  intro A b c he
  obtain ⟨ha,hb⟩ := hf (Pair.rows σ A) b c he
  exact ⟨ha,congrArg (restore k h σ) hb⟩

theorem density (h : Room) (σ : Perm) (f : Trial k l) :
    uniformRate (reroute k h σ f).accept = uniformRate f.accept := by
  let e : Equiv.Perm (Batch l) := Equiv.prodCongr (Pair.rows σ) (Equiv.refl _)
  simp only [uniformRate,Extrapolate.score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv e _ _ (fun _ ↦ rfl)

end Mini.Remix.Roll.Wet.Public.Rounded.Adaptive

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
