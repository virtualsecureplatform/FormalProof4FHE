import FormalProof4FHE.LWE.GSWOneCircularMaskBlockFamily
import FormalProof4FHE.LWE.GSWOneCircularOrbitMaximal

/-! # Recovering all block changes from one fixed shift per unordered pair -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.PairRank
open Restriction Prediction GSWSampling Tangent.Clique

variable {q d n : ℕ} [NeZero q] (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "W" => EuclideanSpace ℝ (Bits n × V)
local notation "U" => space e g p χ D
local notation "Edge" => Triangle.Index d

def secret (u : Edge) := join e Bool (Orbit.two u,fun _ ↦ false)

def step (u : Edge) := internal e g p (Orbit.two u)

theorem inside_eq (u : Edge) : inside e g p (secret e u) = step e g p u := by
  rw [inside, secret, Equiv.symm_apply_apply]
  rfl

noncomputable def extract (u : Edge) : W →ₗ[ℝ] (V → ℝ) where
  toFun x y := x (secret e u, y - exterior e g p (secret e u))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extract_change (u : Edge) (f : V → ℝ) (y : V) :
    extract e g p u (change e g p f) y = f (y + step e g p u) - f y := by
  let s := secret e u
  change f (y - exterior e g p s + Direct.signal g p s ∅) -
    f (y - exterior e g p s + exterior e g p s) = _
  rw [sub_add_cancel, exterior, inside_eq]
  congr 2
  abel

/-- A zero difference along each pair implies invariance under their entire additive span. -/
theorem stable (f : V → ℝ) (h : ∀ u y, f (y + step e g p u) = f y)
    (z : Orbit.Pivots q d) (y : V) : f (y + Orbit.spread e g p z) = f y := by
  let P := fun w : Orbit.Pivots q d ↦ ∀ x : V, f (x + Orbit.spread e g p w) = f x
  have hz : P 0 := by intro x; rw [Orbit.spread_zero, add_zero]
  have ha (u v : Orbit.Pivots q d) (hu : P u) (hv : P v) : P (u+v) := by
    intro x
    rw [Orbit.spread_add, ← add_assoc, hv, hu]
  have hs (u : Edge) (k : ℕ) : P (k • Triangle.signal 0 (Orbit.two u)) := by
    induction k with
    | zero => rw [zero_smul]; exact hz
    | succ k ih =>
      rw [succ_nsmul]
      exact ha _ _ ih (fun x ↦ by rw [Orbit.phase]; exact h u x)
  have ht (S : Finset Edge) :
      P (∑ u ∈ S, (-z u).val • (Triangle.signal 0 (Orbit.two u) : Orbit.Pivots q d)) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hz
    | @insert i S hi ih => rw [Finset.sum_insert hi]; exact ha _ _ (hs i _) ih
  have hh := ht Finset.univ
  rw [Orbit.generated] at hh
  exact hh y

theorem separate (x : U) (h : ∀ u, extract e g p u x.val = 0) : x = 0 := by
  obtain ⟨f,hf⟩ := preimage e g p χ D x
  have he (u : Edge) (y : V) : f (y + step e g p u) = f y := by
    apply sub_eq_zero.mp
    rw [← extract_change, hf, h]
    rfl
  apply Subtype.ext
  rw [← hf]
  ext i
  change f (i.2 + Direct.signal g p i.1 ∅) - f (i.2 + exterior e g p i.1) = 0
  have hh := stable e g p f he (Triangle.signal 0 (((join e Bool).symm i.1).1))
    (i.2 + exterior e g p i.1)
  rw [Orbit.phase, add_assoc, exterior, inside, sub_add_cancel] at hh
  exact sub_eq_zero.mpr hh

noncomputable def rows (u : Edge) :=
  Submodule.span ℝ (Set.range fun A : Mat ↦ fun y : V ↦
    smooth g p χ D A (y + step e g p u) - smooth g p χ D A y)

noncomputable def localRank (u : Edge) := Module.finrank ℝ (rows e g p χ D u)

theorem image (u : Edge) : (space e g p χ D).map (extract e g p u) = rows e g p χ D u := by
  rw [space, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext A y
  exact extract_change e g p u (smooth g p χ D A) y

theorem lower (u : Edge) : localRank e g p χ D u ≤ rank e g p χ D := by
  rw [localRank, ← image]
  exact Submodule.finrank_map_le _ _

theorem upper : rank e g p χ D ≤ ∑ u, localRank e g p χ D u := by
  let F (u : Edge) : U →ₗ[ℝ] rows e g p χ D u :=
    ((extract e g p u).comp (space e g p χ D).subtype).codRestrict _ (fun x ↦ by
      rw [← image]
      exact ⟨x.val,x.property,rfl⟩)
  have inj : Function.Injective (LinearMap.pi F) := by
    intro x y he
    apply sub_eq_zero.mp
    apply separate e g p χ D
    intro u
    change extract e g p u (x.val - y.val) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (congrFun he u)
  have hb := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at hb
  exact hb

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.PairRank
