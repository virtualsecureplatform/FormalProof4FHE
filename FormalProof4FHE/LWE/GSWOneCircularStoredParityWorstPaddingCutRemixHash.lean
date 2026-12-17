import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRemixIndex

/-! # Supplying every public row by binary sums of a smaller batch -/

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
namespace Mini.Remix

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (publicSamples k)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Wide" => BatchTranscript R n r₀


noncomputable def slackCost (l : ℕ) := (publicSamples k:ℝ) * (1/2:ℝ)^l

theorem hash_price :
    Recycle.cost (count l) r₀ (Fintype.card vec) ≤ slackCost k l := by
  have hh : Fintype.card vec * 2^(2*l) ≤ 2^(count l) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos (modulus l))
      (Nat.le_succ n))).trans ((masking_cardinality_margin l).trans ?_)
    apply Nat.pow_le_pow_right (by decide)
    unfold count errorCount
    omega
  have hu : (Fintype.card vec:ℝ) * (2:ℝ)^(2*l) ≤ 2^(count l) := by exact_mod_cast hh
  unfold slackCost Recycle.cost
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm l 2,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hu

theorem choose_mix (P : Matrix (Fin n) (Fin r₀) R → Prop) :
    ∃ c : Tape, (𝔼 A : Pad l,
      if P (Recycle.rows (Recycle.mix (Recycle.rows.symm A) c)) then (0:ℝ) else 1) ≤
      (𝔼 B, if P B then (0:ℝ) else 1) + slackCost k l := by
  let F := fun B ↦ if P B then (0:ℝ) else 1
  let K := fun (_ : Recycle.Table vec (count l)) (X : Recycle.Table vec r₀) ↦
    (pure (decide (¬P (Recycle.rows X))) : ProbComp Bool)
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (Recycle.hash K)
  have hq (A : Recycle.Table vec (count l)) (X : Recycle.Table vec r₀) :
      Pr[= true | K A X].toReal = F (Recycle.rows X) := by
    by_cases hx : P (Recycle.rows X) <;> simp [K,F,hx]
  rw [PartialSearch.event,PartialSearch.event] at h
  simp only [PartialSearch.event,hq,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,Finset.expect_const Finset.univ_nonempty] at h
  have hu : (𝔼 X, F (Recycle.rows X)) = 𝔼 B, F B :=
    Fintype.expect_equiv Recycle.rows _ F (fun _ ↦ rfl)
  rw [Finset.expect_comm,hu] at h
  obtain ⟨c,_,hc⟩ := Finset.exists_min_image Finset.univ
    (fun c : Tape ↦ 𝔼 A, F (Recycle.rows (Recycle.mix A c))) Finset.univ_nonempty
  have he := Fintype.expect_equiv Recycle.rows.symm
    (fun A : Pad l ↦ F (Recycle.rows (Recycle.mix (Recycle.rows.symm A) c)))
    (fun A ↦ F (Recycle.rows (Recycle.mix A c))) (fun _ ↦ rfl)
  exact ⟨c,he.le.trans ((Finset.le_expect Finset.univ_nonempty hc).trans
    (sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans (hash_price k)))))⟩

end Mini.Remix

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
