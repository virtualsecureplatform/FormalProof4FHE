import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileLocal

/-! # Negligible successful recovery with approximate block certificates -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

noncomputable def localSuccess (d c : ℕ) :=
  mass k (fun s X ↦ f (save X) = s ∧ localCover k f d c X)

theorem local_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (d : ℕ → ℕ) (hr : ∀ᶠ j in Filter.atTop, room j (d j)) (c : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (localSuccess j (F j) (d j) c)) := by
  refine negligible_of_eventuallyLE ?_ (insensitive_secure hl B ((Polynomial.X+1)^c) F hf)
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  apply Finset.expect_le_expect
  intro s _
  apply Span.mono_E
  intro X
  split
  next h =>
    split
    · exact le_rfl
    next hn => exact False.elim (hn ⟨h.1,local_stop j (F j) hj c X h.2⟩)
  split <;> norm_num

theorem quarter_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) (c : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (localSuccess j (F j) (depth j / 4) c)) :=
  local_secure hl B F hf (fun j ↦ depth j / 4)
    ((Filter.eventually_ge_atTop 3).mono fun j hj ↦ quarter j hj) c

theorem sparse_quarter (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) (c : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (fun s X ↦
      F j (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X) = s ∧
        sparse j (F j) (depth j / 4) c X))) := by
  refine negligible_of_le ?_ (quarter_secure hl B F hf c)
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Finset.expect_le_expect
  intro s _
  apply Span.mono_E
  intro X
  split
  next h =>
    obtain ⟨hs,T,ht,hc⟩ := h
    split
    · exact le_rfl
    next hn => exact False.elim (hn ⟨hs,local_of_covered j (F j) _ c X
      (sparse_cover j (F j) _ _ X T ht hc)⟩)
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
