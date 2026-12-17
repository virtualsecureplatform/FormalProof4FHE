import FormalProof4FHE.LWE.GSWOneCircularStoredParity

/-! # Statistical cost of retaining the low digits of the actual noise -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open GSWSelfKey Prediction BoundedMoment GSWStoredSecurityView GSWSampling
open Overlap (count parity count_label choose choice_bind agree agreement wrong)

variable {q n m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Tape" => Fin m → ZMod q
local notation "Masks" => Matrix (Fin n) (Fin m) (ZMod q)
variable (K : BatchTranscript (ZMod q) n m → ProbComp Bool)


def low (Y : Tape) : Tape := fun i ↦ ((Y i).val % 2^a : ℕ)
def upper (Y : Tape) : Tape := fun i ↦ ((Y i).val / 2^a : ℕ)

theorem split (Y : Tape) :
    low a Y + (2 : ZMod q)^a • upper a Y = Y := by
  funext i
  change (((Y i).val % 2^a : ℕ) : ZMod q) + (2:ZMod q)^a * (((Y i).val / 2^a : ℕ) : ZMod q) = _
  simpa using congrArg (Nat.cast : ℕ → ZMod q) (Nat.mod_add_div (Y i).val (2^a))

open TFHE.NoiseBounds
variable (R rounds : ℕ)
local notation "W" => UniformInterval.sample q R rounds

theorem low_cost (Y : Tape) :
    tvDist ((low a Y + ·) <$> ProbComp.sampleIID m W) (ProbComp.sampleIID m W) ≤
      Reduction.loss m R rounds (2^a) := by
  refine (FiniteProduct.tvDist_add_fin_mOfFn_le_sum m W (low a Y)).trans ?_
  unfold Reduction.loss
  refine le_trans (b := ∑ _ : Fin m, (((2^a:ℕ) : ℝ) / (2 * R + 1) +
    2 * (1 / 2 : ℝ) ^ rounds)) ?_ (by simp [mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hb : (LatticeCrypto.centeredRepr (low a Y i)).natAbs ≤ 2^a :=
    (centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ (by positivity)).le
  gcongr

def translate (Y : Tape) (X : Raw) := high a K (X.1, X.2 + Y)

theorem remove_upper (Y : Tape) (X : Raw) :
    evalDist (translate a K Y X) = evalDist (translate a K (low a Y) X) := by
  unfold translate high smear
  let E := Equiv.addRight (upper a Y)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  simp only [E, Equiv.coe_addRight, smul_add]
  congr 2
  conv_lhs => rw [← split a Y]
  abel

variable (s : Bits n) (f : Fin m → ZMod q)

theorem translate_cost (Y : Tape) :
    (draw W s f >>= translate a K Y).boolDistAdvantage (draw W s f >>= high a K) ≤
      Reduction.loss m R rounds (2^a) := by
  let H := fun (A : Masks) (e : Tape) ↦ high a K (A, vecMul (binaryEmbed s) A + f + e)
  have ht : evalDist (draw W s f >>= translate a K Y) =
      evalDist (do
        let A ← $ᵗ Masks
        let e ← (low a Y + ·) <$> ProbComp.sampleIID m W
        H A e) := by
    simp only [draw, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine evalDist_bind_congr' _ fun e ↦ ?_
    rw [remove_upper]
    simp only [translate, H, add_assoc, add_comm e]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl ht]
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans ?_
  simp only [draw, bind_assoc, pure_bind]
  apply tvDist_bind_left_le_const'
  intro A
  exact (tvDist_bind_right_le (H A) _ _).trans (low_cost a R rounds Y)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
