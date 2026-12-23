import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileRandom

/-! # Removing the internal quadratic contribution on a secret block -/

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

def removed (s : Secret k) : Batch k :=
  pad e (Worst.internal k e (((Restriction.join e Bool).symm s).1))

def altered (s : Secret k) (v : View k) :=
  save (readView g (maskingView g v) - removed k e s)

def passes (s : Secret k) (X : Batch k) :=
  test k f (altered k e s (save X)) = true

noncomputable def mass (P : Secret k → Batch k → Prop) :=
  𝔼 s, expectation (fixedKey s) (fun X ↦ if P s X then (1:ℝ) else 0)

theorem altered_face (b : Bits (N - r k)) (s : Bits (r k)) :
    let t := Restriction.join e Bool (s,b)
    expectation (fixedKey t) (fun X ↦ if passes k f e t X then (1:ℝ) else 0) =
      𝔼 B, prefixResponse k f e (exterior g PP e b B) 0 s := by
  let t := Restriction.join e Bool (s,b)
  let D : ViewObserver k := fun v ↦ prefixTest k f (altered k e t v)
  have hh := face_law k e b s D
  have he (B : Masks (modulus k) (N - r k) M) :
      onHalf g PP D e (pad e (Worst.internal k e s) + exterior g PP e b B) =
      onHalf g PP (prefixTest k f) e (pad e 0 + exterior g PP e b B) := by
    funext x
    have hz : pad e (0 : HalfAt r k) = 0 := by
      refine Prod.ext ?_ rfl
      ext i j
      change Sum.elim (0 : Masks (modulus k) (r k) M)
        (0 : Masks (modulus k) (N-r k) M) (e.symm i) j = 0
      cases e.symm i <;> rfl
    simp only [onHalf,Tangent.Clique.Direct.Reorder.Block.Fixed.shifted,liftObserver,D,
      altered,readView_storeTranscript,removed,t,Equiv.symm_apply_apply,hz,zero_add]
    rw [add_comm (pad e (Worst.internal k e s)),← add_assoc,add_sub_cancel_right]
  simp_rw [he] at hh
  refine Eq.trans ?_ hh
  rw [Extrapolate.score,PartialSearch.event]
  apply congrArg (expectation _)
  funext X
  simp only [passes,D,prefixTest,liftObserver,probOutput_pure,t]
  by_cases hx : test k f (altered k e (Restriction.join e Bool (s,b)) (save X)) = true <;>
    simp [hx,eq_comm]

theorem uniform (P : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j, 3 ≤ j → ∀ F : Guess j, Fits j F (P.eval j) → ∀ E : LayoutAt r j,
        mass j (passes j F E) ≤ ε j := by
  obtain ⟨ε,he,hm⟩ := prefix_menu P 1 hl
  refine ⟨ε,he,?_⟩
  intro j hj F hf E
  unfold mass
  rw [← Fintype.expect_equiv (Restriction.join E Bool)
    (fun x ↦ expectation (fixedRealView (p := publicSamples j) (native j) (fresh j)
      (Restriction.join E Bool x)) (fun X ↦
        if passes j F E (Restriction.join E Bool x) X then (1:ℝ) else 0)) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro b _
  simp_rw [altered_face]
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro B _
  exact hm j hj F hf E _ (fun _ ↦ 0) (fun _ ↦ ⟨0,by simp⟩)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
