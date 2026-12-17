import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeAll

/-! # Choosing the first successful progression using only public acceptance bits -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope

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


abbrev Choice (m q : ℕ) := Fin (m*q) × Fin m × Fin m


def valid (m q : ℕ) (P : T → Prop) (X : Fin (m*q) → T) (t : ℕ) (z : Choice m q) :=
  z.2.1 < z.2.2 ∧ P (point k t (X z.1) z.2.1.val) ∧ P (point k t (X z.1) z.2.2.val)

def wins (m q : ℕ) (P : T → Prop) (X : Fin (m*q) → T) (t : ℕ) (z : Choice m q) :=
  valid k m q P X t z ∧ ∀ y, valid k m q P X t y →
    Fintype.equivFin _ z ≤ Fintype.equivFin _ y

theorem unique (m q : ℕ) (P : T → Prop) (X : Fin (m*q) → T) (t : ℕ) (y z : Choice m q)
    (hy : wins k m q P X t y) (hz : wins k m q P X t z) : y = z :=
  (Fintype.equivFin _).injective (le_antisymm (hy.2 z hz.1) (hz.2 y hy.1))

theorem winner (m q : ℕ) (P : T → Prop) (X : Fin (m*q) → T) (hn : ¬missing k m q P X) (t : ℕ) (ht : t < w) :
    ∃ z, wins k m q P X t z := by
  have he : ∃ i, hit k t m P (X i) := by
    by_contra! h
    exact hn ⟨⟨t,ht⟩,h⟩
  obtain ⟨i,a,b,h⟩ := he
  let S := Finset.univ.filter (valid k m q P X t)
  have hs : S.Nonempty := ⟨(i,a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨z,hz,hu⟩ := Finset.exists_min_image S (Fintype.equivFin _) hs
  exact ⟨z,(Finset.mem_filter.mp hz).2,fun y hy ↦ hu y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩

noncomputable def gap (m q : ℕ) (P : T → Prop) (X : Fin (m*q) → T) (t : ℕ) :=
  if ∃ z, wins k m q P X t z then
    ∑ z : Choice m q, if wins k m q P X t z then z.2.2.val - z.2.1.val else 0
  else 1

noncomputable def chosen (m q : ℕ) (P : T → Prop) (X : Fin (m*q) → T) (F : T → Equation k) (t : ℕ) :=
  ∑ z : Choice m q, if wins k m q P X t z then
    F (point k t (X z.1) z.2.2.val) - F (point k t (X z.1) z.2.1.val) else 0

theorem selected (m q : ℕ) (P : T → Prop) (X : Fin (m*q) → T) (F : T → Equation k) (t : ℕ) (z : Choice m q) (hz : wins k m q P X t z) :
    gap k m q P X t = z.2.2.val - z.2.1.val ∧ chosen k m q P X F t =
    F (point k t (X z.1) z.2.2.val) - F (point k t (X z.1) z.2.1.val) := by
  have he (y : Choice m q) : wins k m q P X t y ↔ y = z :=
    ⟨fun hy ↦ unique k m q P X t y z hy hz,fun h ↦ h.symm ▸ hz⟩
  simp [gap,chosen,he]

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
