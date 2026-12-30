import FormalProof4FHE.LWE.GSWOneCircularSeedRepairAverage

/-! # Paying for the vertex values needed at each input -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedRepair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open UniversalShuffle (mark Valid)
open SeedTransform (Maps Admissible)

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k

theorem equal_mass (U : Finset (Fin d)) (s : Ks) :
    (𝔼 r : Ks, if ∀ i ∈ U, r i = s i then (1:ℝ) else 0) = 1 / (2:ℝ)^U.card := by
  let e := Equiv.piEquivPiSubtypeProd (fun x ↦ x ∈ U) (fun _ ↦ Bool)
  let c : U → Bool := fun i ↦ s i
  rw [Fintype.expect_equiv e _ (fun q ↦ if q.1 = c then (1:ℝ) else 0) (by
    intro r
    suffices (∀ i ∈ U, r i = s i) ↔ (e r).1 = c by simp only [this]
    exact ⟨fun h ↦ funext fun x ↦ h x x.property,
      fun h i hi ↦ congrFun h ⟨i,hi⟩⟩)]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  change (𝔼 x : U → Bool, 𝔼 _ : {i // i ∉ U} → Bool, if x = c then (1:ℝ) else 0) = _
  simp only [Fintype.expect_const]
  simp

def Cylinder (z : ℕ) (R : Ks → Tr → Tr) (X : Tr) :=
  ∃ (U : Finset (Fin d)) (s : Ks), U.card ≤ PrecisionBudget.span k * z ∧
    ∀ r : Ks, (∀ i ∈ U, r i = s i) → Valid k (R r X)

theorem agree {z : ℕ} {R : Ks → Tr → Tr} {X : Tr} (h : Cylinder k z R X) :
    1 ≤ (((k+1)^z : ℕ) : ℝ) * 𝔼 r, mark k (R r X) := by
  obtain ⟨U,s,hU,h⟩ := h
  have hle : 1/(2:ℝ)^U.card ≤ 𝔼 r, mark k (R r X) := by
    rw [← equal_mass k U s]
    refine Finset.expect_le_expect fun r _ ↦ ?_
    unfold mark
    split
    · rw [ite_eq_left (h r ‹_›)]
    split <;> norm_num
  have hc : 2^U.card ≤ (k+1)^z := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hU).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) _
  rw [mul_comm]
  exact ((div_le_iff₀ (by positivity)).mp hle).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc)
      ((by positivity : 0 ≤ 1/(2:ℝ)^U.card).trans hle))

end

section

theorem vertices (Z : Maps) (R : ∀ i, Bits (aux i) → IntervalTriangle.Table i →
    IntervalTriangle.Table i) (hl : OuterLWE.Secure FreeSet.index aux)
    (ha : Admissible Z) {C : Polynomial ℕ} (hb : Cheap R C) (hp : Preserves Z R)
    {z : ℕ} (ho : Often (fun i ↦ Cylinder i z (R i))) :
    Operational.Reusable noise ∧ Full := by
  refine family Z R hl ha hb hp ho (D := (Polynomial.X+1)^z) ?_
  filter_upwards with i X hx
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact agree i hx

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedRepair
