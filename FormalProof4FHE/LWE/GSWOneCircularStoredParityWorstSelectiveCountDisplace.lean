import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileCertificate
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountPaths

/-! # Moving a quadratic correction to an unread mask entry -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
local notation "Idx" => Fin (Fragile.prime k ^ 2)
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k) (l : Reads k) (r : TraceMap k)


def completeCols : Finset (Fin M) :=
  Finset.univ.filter fun j ↦ ∀ a, s a = true → l a j = true

def skips (i : Fin (Fragile.prime k ^ 2)) (s : Secret k) (l : Reads k) : Prop :=
  ∀ j ∈ completeCols k s l, Avoid.touches (Fragile.grid k i) (native k) (publicSamples k) j = false

noncomputable def displacement (i : Fin (Fragile.prime k ^ 2)) (s : Secret k) (l : Reads k) : Matrix (Fin N) (Fin M) (ZMod (modulus k)) := Matrix.of fun a j ↦
  if a = chooseRow k l s j then (removed k (Fragile.grid k i) s).2 j else 0

theorem displacement_dot (hs : ∃ a, s a = true) :
    binaryEmbed s ᵥ* displacement k i s l = (removed k (Fragile.grid k i) s).2 := by
  funext j
  have h := choose_active k (fun _ ↦ false) l s j rfl hs
  simp [displacement,vecMul,dotProduct,mul_ite,binaryEmbed,h]

theorem displacement_hidden (h : skips k i s l) (a : Fin N) (j : Fin M)
    (ha : l a j = true) : displacement k i s l a j = 0 := by
  by_cases he : ∃ b, s b = true ∧ l b j = false
  · have hn : a ≠ he.choose := by
      rintro rfl
      exact Bool.false_ne_true (he.choose_spec.2.symm.trans ha)
    simp [displacement,chooseRow,dite_eq_left he,hn]
  push Not at he
  have hj := h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a ha ↦ Bool.eq_true_of_not_eq_false (he a ha)⟩)
  simp [displacement,Fragile.untouched k _ s j hj]

theorem displace_law (hs : ∃ a, s a = true) (D : Batch k → ℝ) :
    (expectation (key s) fun X ↦ D (X.1 + displacement k i s l,X.2)) =
    (expectation (key s) fun X ↦ D (X - removed k (Fragile.grid k i) s)) := by
  have hm : (removed k (Fragile.grid k i) s).1 = 0 := by rw [Fragile.removed_eq]
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure]
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Fintype.sum_equiv (Equiv.addRight (displacement k i s l)) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext e
  apply congrArg D
  refine Prod.ext ?_ ?_
  · simp [hm]
  simp only [Prod.snd_sub,Equiv.coe_addRight,vecMul_add,displacement_dot k i s l hs]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
