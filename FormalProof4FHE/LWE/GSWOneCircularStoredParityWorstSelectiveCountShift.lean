import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountReset

/-! # Secret-dependent translations with the same inner product -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k

local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k



local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open scoped Classical



open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWMixedStoredView
local notation "read" => unpack (native k) (publicSamples k)



open Fragile (freshJoint)
open Correction.Affine.Rigidity.Public (swap)


local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)

theorem shift_same (s : Secret k) (D : Batch k → ℝ) (U V : Table k)
    (h : binaryEmbed s ᵥ* U = binaryEmbed s ᵥ* V) :
    (expectation (key s) fun X ↦ D (X.1 + U,X.2)) =
    (expectation (key s) fun X ↦ D (X.1 + V,X.2)) := by
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure]
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Fintype.sum_equiv (Equiv.addRight (U - V)) _ _ fun A ↦ ?_
  simp only [Equiv.coe_addRight,vecMul_add,vecMul_sub,h,sub_self,add_zero,
    add_assoc A (U - V) V,sub_add_cancel]

theorem shift_uniform (X : Batch k) (D : Batch k → ℝ) :
    (expectation ($ᵗ Table k) fun B ↦ D (X.1 + mix k I 0 B,X.2)) =
    (expectation ($ᵗ Table k) fun B ↦ D (mix k I X.1 B,X.2)) := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Fintype.sum_equiv (Equiv.addLeft X.1) _ _ fun B ↦ ?_
  have he : X.1 + mix k I 0 B = mix k I X.1 (X.1 + B) := by
    ext l j
    cases hj : I j <;> simp [mix,hj]
  rw [he,Equiv.coe_addLeft]

abbrev Shift (j : ℕ) := Secret j → Table j → Table j

def matchesMask (T : Shift k) : Prop :=
  ∀ s B, binaryEmbed s ᵥ* T s B = binaryEmbed s ᵥ* mix k I 0 B

variable (T : Shift k)

noncomputable def shiftedWins :=
  expectation (freshJoint k) fun x ↦ expectation ($ᵗ Table k) fun B ↦
    if f (save (x.2.1 + T x.1 B,x.2.2)) = x.1 then (1:ℝ) else 0

theorem shift_law (ht : matchesMask k I T) :
    shiftedWins k f T =
    expectation ($ᵗ Table k) (fun B ↦ wins k (f ∘ resetMask k I B)) := by
  simp only [shiftedWins,wins_joint,freshJoint,Span.bind_E,expectation_pure,
    Function.comp_apply,resetMask,unpack,readView_storeTranscript]
  rw [swap ($ᵗ Table k) ($ᵗ Secret k)]
  apply congrArg (expectation _)
  funext s
  let D := fun X : Batch k ↦ if f (save X) = s then (1:ℝ) else 0
  rw [swap (key s) ($ᵗ Table k)]
  refine Eq.trans (b := expectation ($ᵗ Table k) (fun B ↦
    expectation (key s) fun X ↦ D (X.1 + mix k I 0 B,X.2))) ?_ ?_
  · exact congrArg (expectation _) (funext fun B ↦ shift_same k s D _ _ (ht s B))
  rw [swap,swap ($ᵗ Table k) (key s)]
  exact congrArg (expectation _) (funext fun X ↦ shift_uniform k I X D)

variable (S : ∀ j, Finset (Fin (dimension j)))
    (P : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (hs : ∀ᶠ j in Filter.atTop, scale j ^ 4 + (S j).card ≤ dimension j)

include hf hs in
theorem shifted_secure (hl : Hard size) (L : ∀ j, Shift j)
    (ht : ∀ j, matchesMask j (incident j (S j)) (L j)) :
    negligible (fun j ↦ ENNReal.ofReal (shiftedWins j (F j) (L j))) := by
  simp_rw [fun j ↦ shift_law j _ (F j) _ (ht j)]
  exact reset_secure S P F hf hs hl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
