import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyIsolation

/-! # Counting successful isolated proposals against a uniform SIS challenge -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open ErrorBits (parity parity_val)
local notation "vec" => Fin pub → R

variable (p : Partition k) (X : Batch k)
local notation "coins" => ($ᵗ Padding k)
local notation "seeds" => ($ᵗ Seeds k)

noncomputable def target (H : Seeds k) (u : Flags k) : V :=
  syndrome k s (visible k X) H + binarySubsetSum H u

theorem count_bound (a : Label k) (H : Seeds k) (D : (Fin N → R) → Prop) :
    (expectation ($ᵗ Hidden k) fun b ↦
      if unique k p (p.symm (a,b)) H ∧ D (target k s X H (p.symm (a,b))) then (1:ℝ) else 0)
      ≤ 2 * expectation ($ᵗ V) (fun y ↦ if D y then (1:ℝ) else 0) := by
  let t := fun b ↦ target k s X H (p.symm (a,b))
  let I := Finset.univ.filter fun b ↦ unique k p (p.symm (a,b)) H ∧ D (t b)
  have hc : I.card ≤ (Finset.univ.filter D).card := by
    apply Finset.card_le_card_of_injOn t
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2.2⟩
    intro b hb c _ he
    have hu := (Finset.mem_filter.mp hb).2.1
    unfold t target at he
    rw [add_right_inj] at he
    have hh := hu (p.symm (a,c)) (by simp) he.symm
    exact (congrArg Prod.snd (p.symm.injective hh)).symm
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
    ← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,← density,Nat.cast_mul,Nat.cast_ofNat,
    ← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

variable (D : Label k → Challenge k → Prop)

def passed (H : Seeds k) (A : Padding k) (u : Flags k) :=
  unique k p u H ∧ D (p u).1 (assemble k (H,A,target k s X H u))

theorem label_bound (a : Label k) :
    (expectation seeds fun H ↦ expectation coins fun A ↦
      expectation ($ᵗ Hidden k) fun b ↦
        if passed k s p X D H A (p.symm (a,b)) then (1:ℝ) else 0) ≤
      2 * expectation ($ᵗ Challenge k) (fun C ↦ if D a C then (1:ℝ) else 0) := by
  rw [split_uniform,← expectation_const_mul]
  apply Span.mono_E
  intro H
  have he (F : Output k → ℝ) : expectation ($ᵗ Output k) F =
      expectation coins (fun A ↦ expectation ($ᵗ V) fun y ↦ F (A,y)) := by
    simp_rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    rw [← Finset.univ_product_univ,Finset.expect_product]
  rw [he,← expectation_const_mul]
  apply Span.mono_E
  intro A
  simp only [passed,Equiv.apply_symm_apply]
  exact count_bound k s p X a H (fun y ↦ D a (assemble k (H,A,y)))

theorem flag_bound {r : ℝ} (h : ∀ a,
    (expectation ($ᵗ Challenge k) fun C ↦ if D a C then (1:ℝ) else 0) ≤ r) :
    (expectation seeds fun H ↦ expectation coins fun A ↦
      expectation ($ᵗ Flags k) fun u ↦ if passed k s p X D H A u then (1:ℝ) else 0) ≤ 2*r := by
  have he (f : Flags k → ℝ) : expectation ($ᵗ Flags k) f =
      expectation ($ᵗ Label k) (fun a ↦ expectation ($ᵗ Hidden k) fun b ↦ f (p.symm (a,b))) := by
    simp_rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    rw [← Fintype.expect_equiv p.symm (fun i ↦ f (p.symm i)) f (fun _ ↦ rfl)]
    rw [← Finset.univ_product_univ,Finset.expect_product]
  simp_rw [he,swap coins ($ᵗ Label k)]
  rw [swap seeds ($ᵗ Label k)]
  conv_rhs => rw [← expectation_const ($ᵗ Label k) (2*r)]
  exact Span.mono_E _ fun a ↦ (label_bound k s p X D a).trans
    (mul_le_mul_of_nonneg_left (h a) (by norm_num))


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
