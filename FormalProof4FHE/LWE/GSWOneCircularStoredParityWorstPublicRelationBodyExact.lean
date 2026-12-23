import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyIsolatedGame

/-! # Exact counting of successful uniform matrix inputs -/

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

theorem promise_of_unique (H : Seeds k) (A : Padding k) (u : Flags k)
    (hu : unique k p u H) :
    promise k s p (visible k X) (p u).1 (assemble k (H,A,target k s X H u)) := by
  have h := promise_true k s p (write k X u) H A (by rwa [read_write])
  have hv : visible k (write k X u) = visible k X := overwrite k X _ _
  simpa only [hv,read_write,instanceOf,syndrome_write,target] using h

theorem exact_count (a : Label k) (H : Seeds k) (A : Padding k) (D : (Fin N → R) → Prop) :
    (expectation ($ᵗ Hidden k) fun b ↦
      if unique k p (p.symm (a,b)) H ∧ D (target k s X H (p.symm (a,b))) then (1:ℝ) else 0)
      = 2 * expectation ($ᵗ V) (fun y ↦
        if promise k s p (visible k X) a (assemble k (H,A,y)) ∧ D y then (1:ℝ) else 0) := by
  let t := fun b ↦ target k s X H (p.symm (a,b))
  let I := Finset.univ.filter fun b ↦ unique k p (p.symm (a,b)) H ∧ D (t b)
  let K := Finset.univ.filter fun y ↦ promise k s p (visible k X) a (assemble k (H,A,y)) ∧ D y
  have hc : I.card = K.card := by
    apply Finset.card_bij (fun b _ ↦ t b)
    · intro b hb
      obtain ⟨hu,hd⟩ := (Finset.mem_filter.mp hb).2
      have hp := promise_of_unique k s p X H A _ hu
      rw [Equiv.apply_symm_apply] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hd⟩
    · intro b hb c _ he
      have hu := (Finset.mem_filter.mp hb).2.1
      unfold t target at he
      rw [add_right_inj] at he
      have hh := hu (p.symm (a,c)) (by simp) he.symm
      exact (congrArg Prod.snd (p.symm.injective hh)).symm
    intro y hy
    obtain ⟨⟨Y,hc,hu⟩,hd⟩ := (Finset.mem_filter.mp hy).2
    unfold compatible at hc
    rw [Equiv.symm_apply_apply] at hc hu
    obtain ⟨hv,ha,he⟩ := hc
    change (p (flags k Y)).1 = a at ha
    change syndrome k s Y H = y at he
    have hf : p.symm (a,(p (flags k Y)).2) = flags k Y := by rw [← ha]; simp
    have ht : t (p (flags k Y)).2 = y := by
      unfold t target
      rw [hf,← hv,← syndrome_write,write_self,he]
    refine ⟨(p (flags k Y)).2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,ht⟩
    · rwa [hf]
    rwa [ht]
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
    ← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,← density,Nat.cast_mul,Nat.cast_ofNat,
    ← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact congrArg (fun n : ℕ ↦ (n:ℝ) / Fintype.card (Hidden k)) hc

variable (D : Label k → Challenge k → Prop)

theorem label_exact (a : Label k) :
    (expectation seeds fun H ↦ expectation coins fun A ↦
      expectation ($ᵗ Hidden k) fun b ↦
        if passed k s p X D H A (p.symm (a,b)) then (1:ℝ) else 0) =
      2 * expectation ($ᵗ Challenge k) (fun C ↦ if promise k s p (visible k X) a C ∧ D a C then (1:ℝ) else 0) := by
  rw [split_uniform,← expectation_const_mul]
  apply congrArg (expectation _)
  funext H
  have he (F : Output k → ℝ) : expectation ($ᵗ Output k) F =
      expectation coins (fun A ↦ expectation ($ᵗ V) fun y ↦ F (A,y)) := by
    simp_rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    rw [← Finset.univ_product_univ,Finset.expect_product]
  rw [he,← expectation_const_mul]
  apply congrArg (expectation _)
  funext A
  simp only [passed,Equiv.apply_symm_apply]
  exact exact_count k s p X a H A (fun y ↦ D a (assemble k (H,A,y)))


theorem flag_exact :
    (expectation seeds fun H ↦ expectation coins fun A ↦
      expectation ($ᵗ Flags k) fun u ↦ if passed k s p X D H A u then (1:ℝ) else 0) =
    2 * expectation ($ᵗ Label k) (fun a ↦ expectation ($ᵗ Challenge k) fun C ↦
      if promise k s p (visible k X) a C ∧ D a C then (1:ℝ) else 0) := by
  have he (f : Flags k → ℝ) : expectation ($ᵗ Flags k) f =
      expectation ($ᵗ Label k) (fun a ↦ expectation ($ᵗ Hidden k) fun b ↦ f (p.symm (a,b))) := by
    simp_rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    rw [← Fintype.expect_equiv p.symm (fun i ↦ f (p.symm i)) f (fun _ ↦ rfl)]
    rw [← Finset.univ_product_univ,Finset.expect_product]
  simp_rw [he,swap coins ($ᵗ Label k)]
  rw [swap seeds ($ᵗ Label k),← expectation_const_mul]
  exact congrArg (expectation _) (funext (label_exact k s p X D))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
