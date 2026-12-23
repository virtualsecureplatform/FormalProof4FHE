import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRetryTrial

/-! # Recycling with the original masks as side information -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)

noncomputable def mixPrice (l : ℕ) := (count l:ℝ) * (1/2:ℝ)^l

theorem hash_bound :
    Recycle.cost (count l) (count l) (Fintype.card vec) ≤ mixPrice l := by
  have hh : Fintype.card vec * 2^(2*l) ≤ 2^(count l) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos (modulus l))
      (Nat.le_succ n))).trans ((masking_cardinality_margin l).trans ?_)
    apply Nat.pow_le_pow_right (by decide)
    unfold count errorCount
    omega
  have hu : (Fintype.card vec:ℝ) * (2:ℝ)^(2*l) ≤ 2^(count l) := by exact_mod_cast hh
  unfold mixPrice Recycle.cost
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm l 2,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hu

noncomputable def mixed (A : Pad l) (c : Tape) :=
  Recycle.rows (Recycle.mix (Recycle.rows.symm A) c)

theorem hashed (P : Pad l → Pad l → Prop) :
    (𝔼 A, 𝔼 c, flag (P A (mixed A c))) ≤ (𝔼 A, 𝔼 B, flag (P A B)) + mixPrice l := by
  let K := fun (A X : Recycle.Table vec (count l)) ↦
    (pure (decide (P (Recycle.rows A) (Recycle.rows X))) : ProbComp Bool)
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (Recycle.hash K)
  have hq (A X : Recycle.Table vec (count l)) :
      Pr[= true | K A X].toReal = flag (P (Recycle.rows A) (Recycle.rows X)) := by
    by_cases hx : P (Recycle.rows A) (Recycle.rows X) <;> simp [K,flag,hx]
  rw [PartialSearch.event,PartialSearch.event] at h
  simp only [PartialSearch.event,hq,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card] at h
  have eq (G : Pad l → ℝ) : (𝔼 A, G A) = 𝔼 A, G (Recycle.rows A) :=
    (Fintype.expect_equiv Recycle.rows _ G (fun _ ↦ rfl)).symm
  have eq' (A : Pad l) : (𝔼 B, flag (P A B)) = 𝔼 B, flag (P A (Recycle.rows B)) := eq _
  rw [eq (fun A ↦ 𝔼 c, flag (P A (mixed A c))),eq (fun A ↦ 𝔼 B, flag (P A B))]
  simp only [eq',mixed,Equiv.symm_apply_apply]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans hash_bound))

end Mini.Remix.Roll

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
