module
public import FormalProof4FHE.HasteBoots.HayateOneOracle

@[expose] public section
/-!
# Commutation and online recording for a shared hash oracle

This instantiates the mixed P2 and P5 games with a single oracle and
one extraction key per public package. The bound charges every key in
the occupied set. Keys can request different lists of commitments.
It covers ordinary queries, extraction and the checked reads in the
recording game. No efficient realization of the probes is asserted.
-/
namespace FormalProof4FHE.HasteBoots.HayateRecording

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open HayateDatabase (Probe)
open HayateOneOracle (Output extractor single joint)
open Quantum OracleSpec Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
universe v w

variable {X C A B Z : Type} {n : ℕ} (enc : X ↪ Input) (p : C → Probe A n) (response : Option A → B)

def com (n t : ℕ) : ℝ≥0∞ := 24 * (((t+1+n : ℕ) : ℝ≥0∞) / 2^512)

def rate (n t : ℕ) : ℝ := 24 * (((t+t*n : ℕ) : ℝ) / 2^512)

def online (n t : ℕ) (w : ℝ≥0∞) : ℝ≥0∞ :=
  min 1 ((∑ j ∈ range t, ENNReal.ofReal (rate n j)) * min w (t : ℝ≥0∞))

section
variable [Fintype X] [DecidableEq X] [UniformAnswerMeasure (X →ₒ Digest)]

theorem com_error (t : ℕ) : comBoundError (extractor enc p response) t ≤ com n t := by
  unfold comBoundError com
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  exact iSup_le fun i => iSup_le fun tic => iSup_le fun D => single enc p response tic D i _

theorem step (t : ℕ) (i : Fin 1) (keys : Finset (TpIC 1 C)) (pos : 1 ≤ keys.card)
    (ht : keys.card ≤ t) (Dfix : Fin 1 → Database X Digest) :
    24 * (Database.instability (fun D => fun q : keys =>
      (extractor enc p response).extract q.val (Function.update Dfix i D)) (t - keys.card + 1)).toReal ≤
        rate n t := by
  have le := ENNReal.toReal_mono (by finiteness)
    (joint enc p response keys Dfix i (t - keys.card + 1))
  simp only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast] at le
  have h : t - keys.card + 1 + keys.card*n ≤ t+t*n :=
    Nat.add_le_add (by omega) (Nat.mul_le_mul_right n ht)
  refine mul_le_mul_of_nonneg_left (le.trans ?_) (by norm_num)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

variable [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (code : TpDCode 1 (Output B) Z)

theorem commute :
    ComBound.{v,w} (compressedVCOracle 1 X Digest) (extractor enc p response) code (com n) :=
  (comBound_compressedVCOracle _ _).mono (com_error enc p response)

theorem record [Fintype B] [DecidableEq B] :
    OnlineIndistinguishable.{v,w} (compressedVCOracle 1 X Digest) (extractor enc p response) code
      (fun t w _ _ => online n t w) :=
  compressed_online_of_instability _ _ (rate n) (fun _ => by unfold rate; positivity) (step enc p response)

end

theorem com_numeric {t : ℕ} (ht : t ≤ 2^67) (hn : n ≤ 2^45) : com n t ≤ 1/2^439 := by
  have h : t+1+n ≤ 2^68 := by omega
  have h' : ((t+1+n : ℕ) : ℝ≥0∞) ≤ 2^68 := by exact_mod_cast h
  refine (mul_le_mul (by norm_num : (24 : ℝ≥0∞) ≤ 2^5)
    (ENNReal.div_le_div_right h' _) bot_le bot_le).trans ?_
  apply le_of_eq
  rw [← mul_div_assoc,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness),← pow_add,← pow_add,mul_one]

theorem one_step {t : ℕ} (ht : t ≤ 2^67) (hn : n ≤ 2^45) :
    ENNReal.ofReal (rate n t) ≤ 1/2^394 := by
  have h : t+t*n ≤ 2^113 := by
    exact (Nat.add_le_add ht (Nat.mul_le_mul ht hn)).trans (by decide +kernel)
  have h' : ((t+t*n : ℕ) : ℝ) ≤ 2^113 := by exact_mod_cast h
  have h'' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h'
    (by positivity : (0:ℝ) ≤ 2^512)) (by norm_num : (0:ℝ) ≤ 24)
  have small : rate n t ≤ (1:ℝ)/2^394 := h''.trans (by norm_num)
  simpa only [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^394),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal small

theorem online_numeric {t : ℕ} (ht : t ≤ 2^67) (hn : n ≤ 2^45) (w : ℝ≥0∞) :
    online n t w ≤ 1/2^260 := by
  have h' : (t : ℝ≥0∞) ≤ 2^67 := by exact_mod_cast ht
  have h : ∑ j ∈ range t, ENNReal.ofReal (rate n j) ≤ (2:ℝ≥0∞)^67 * (1/2^394) := by
    refine (sum_le_sum (fun j hj => one_step ((mem_range.mp hj).le.trans ht) hn)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h' bot_le
  refine (min_le_right _ _).trans ((mul_le_mul h ((min_le_right _ _).trans h')
    bot_le bot_le).trans ?_)
  apply le_of_eq
  rw [mul_right_comm,← pow_add,← mul_div_assoc,mul_one,ENNReal.div_eq_div_iff
    (by positivity) (by finiteness) (by positivity) (by finiteness),← pow_add,mul_one]

end
end FormalProof4FHE.HasteBoots.HayateRecording
