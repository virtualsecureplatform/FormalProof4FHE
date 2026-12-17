import FormalProof4FHE.LWE.GSWOneCircularStoredParityFibers

/-! # A uniform row with a hidden binary solution and the remaining same-key GSW rows -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Planted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Fibers (conditioned planted weighted)
local notation "avg" => Conditional.mean k

variable (f : Guess k)

noncomputable def reward (s : Secret k) (A : AType) :=
  avg (fun x ↦ Equation.point k f s x A 0)

theorem bounded (s : Secret k) (A : AType) : reward k f s A ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← Conditional.constant k 0]
    exact Trace.mono k fun _ ↦ Equation.nonneg _ _ _ _ _ _
  rw [← Conditional.constant k 1]
  refine Trace.mono k fun x ↦ ?_
  unfold Equation.point Swap.hit
  split <;> norm_num

noncomputable def success := conditioned k (reward k f)

theorem genuine :
    Homogeneous.success k f = planted k (reward k f) := by
  unfold Homogeneous.success Homogeneous.trial Fibers.planted reward Conditional.mean
  simp only [← Finset.mul_expect,Finset.expect_sum_comm]

theorem comparison :
    |Homogeneous.success k f - success k f| ≤ (1/2:ℝ)^k + (1/2:ℝ)^k := by
  rw [genuine]
  exact Fibers.distance k _ (bounded k f)

theorem equivalent (F : ∀ j, Guess j) :
    negligible (fun j ↦ ENNReal.ofReal (Homogeneous.success j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (success j (F j))) := by
  have he := negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
    DiscreteGaussianTail.half_pow_negligible
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h he)
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (comparison j (F j))).1]
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h he)
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (comparison j (F j))).2]

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
    (∀ j l, Builds (Circuit.wires j) {fun x ↦ F j x l} (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (success j (F j)))

theorem oneWay_iff : OneWay ↔ Secure := by
  rw [Homogeneous.Gates.oneWay_iff]
  exact ⟨fun h B F hf ↦ (equivalent F).mp (h B F hf),
    fun h B F hf ↦ (equivalent F).mpr (h B F hf)⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (circular_iff_oneWay hl).trans oneWay_iff

noncomputable def blind (g : AType → Secret k) (s : Secret k) (A : AType) :=
  Swap.hit k s (g A)

theorem alone (g : AType → Secret k) :
    conditioned k (blind k g) ≤ (2:ℝ)^k / (2:ℝ)^N + (1/2:ℝ)^k := by
  have hb (s : Secret k) (A : AType) : blind k g s A ∈ Set.Icc (0:ℝ) 1 := by
    unfold blind Swap.hit; split <;> simp
  have hc := (abs_le.mp (Fibers.comparison k (blind k g) hb)).1
  suffices weighted k (blind k g) ≤ (2:ℝ)^k / (2:ℝ)^N by linarith
  rw [Fibers.weighted,Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_eq_single (g A)]
  · have he : (Fintype.card (Secret k) : ℝ) = (2:ℝ)^N := by simp [Secret,Prediction.Bits]
    rw [he]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [blind,Swap.hit,ite_true,mul_one,Fibers.density]
    split_ifs <;> first | exact le_rfl | positivity
  · intro s _ hs; simp [blind,Swap.hit,Ne.symm hs]
  · simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Planted
