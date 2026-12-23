import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstAffineSupport

/-! # Affine agreement on all unit-weight GSW pair columns -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open scoped Classical

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction

variable (k : ℕ)
local notation "g" => native k
local notation "PP" => publicSamples k

variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "L" => HalfAt r k

local notation "aff" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase
local notation "unitCol" => Orbit.pivot e (native k) (publicSamples k) (Orbit.levels k)

def agrees (t : L) (s : Bits (r k)) : Prop :=
  ∀ u, (internal k e s).2 (unitCol u) = aff g PP t s (unitCol u)

theorem unit_entry (s : Bits (r k)) (i j : Fin (r k)) (h : i ≠ j) :
    (internal k e s).2 (unitCol (Triangle.slot i j h)) =
      -(binaryEmbed s i * binaryEmbed s j) := by
  have hh := Orbit.section_eq e g PP (Orbit.levels k) (Triangle.signal 0 s)
  rw [Orbit.phase] at hh
  have hv := congrFun hh (Triangle.slot i j h)
  rw [Triangle.signal_slot,pow_zero,one_mul] at hv
  exact hv

theorem pair_form (S : Finset (Bits (r k))) (t : L) (i j : Fin (r k)) (h : i ≠ j)
    (hs : ∀ s ∈ S, (internal k e s).2 (unitCol (Triangle.slot i j h)) =
      aff g PP t s (unitCol (Triangle.slot i j h))) :
    represent S (fun x ↦ coord (q := modulus k) S i x * coord S j x) := by
  let u := unitCol (Triangle.slot i j h)
  refine ⟨(-t.2 u,fun l ↦ t.1 l u),?_⟩
  funext x
  have he := hs x.val x.property
  rw [unit_entry] at he
  change -(binaryEmbed x.val i * binaryEmbed x.val j) =
    t.2 u - (binaryEmbed x.val ᵥ* t.1) u at he
  rw [neg_eq_iff_eq_neg] at he
  simp only [form,coord,he,vecMul,dotProduct,neg_sub]
  rw [sub_eq_add_neg,add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

theorem agrees_bound (S : Finset (Bits (r k))) (t : L)
    (hs : ∀ s ∈ S, agrees k e t s) : S.card ≤ r k + 1 := by
  apply card_bound S (q := modulus k)
    (show 1 < modulus k by unfold modulus; exact one_lt_pow₀ (by decide) (by unfold scale; positivity))
  intro i j h
  exact pair_form k e S t i j h fun s hx ↦ hs s hx _

noncomputable def matchSet (t : L) := Finset.univ.filter (agrees k e t)

theorem matchSet_bound (t : L) : (matchSet k e t).card ≤ r k + 1 :=
  agrees_bound k e _ t fun _ h ↦ (Finset.mem_filter.mp h).2

noncomputable def covered {m : ℕ} (t : Fin m → L) := Finset.univ.biUnion (fun i ↦ matchSet k e (t i))

theorem covered_bound {m : ℕ} (t : Fin m → L) :
    (covered k e t).card ≤ m * (r k + 1) := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum
    (fun i _ ↦ matchSet_bound k e (t i))).trans ?_)
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
