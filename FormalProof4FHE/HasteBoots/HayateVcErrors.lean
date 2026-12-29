module
public import FormalProof4FHE.HasteBoots.HayateConditions

@[expose] public section
/-!
# A monotone error envelope for expanded paths

The bounds allow a package of up to 2^45 rechecked entries, a
path of up to 23 reads, and up to 2^67 calls in each auxiliary game.
The online envelope discards the actual mass and uses the call
bound for the number of occupied keys. The parameters l and k are
the number of positions and the maximum path length.
-/
namespace FormalProof4FHE.HasteBoots.HayateVcErrors

open HayateRecording (com rate online)
open Quantum Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

def offline (k t qs : ℕ) : ℝ≥0∞ :=
  2 * (24 * (t : ℝ≥0∞) * t * (t / 2^512) + 4 * (((qs*k : ℕ) : ℝ≥0∞) / 2^512))

def on (n t : ℕ) : ℝ≥0∞ := (t : ℝ≥0∞) * ENNReal.ofReal (rate n t) * t

def errors (l k : ℕ) : MEErrors where
  sim _ := 0
  com := com (l*k)
  extract _ _ _ u := 2 * (u : ℝ≥0∞) * ((l*k : ℕ) : ℝ≥0∞) / 2^512
  offline t _ _ q := offline k t q
  online t _ _ _ := on (l*k) t

theorem rate_mono (n : ℕ) : Monotone (rate n) := by
  intro a b le
  unfold rate
  gcongr

theorem monotone (l k : ℕ) : (errors l k).Monotone := by
  refine ⟨fun _ _ _ => le_rfl,?_,?_,?_⟩
  · intro a b le
    simp only [errors,com]
    gcongr
  · intro a b h
    rcases h with ⟨ht,_,_,hq⟩
    simp only [errors,offline]
    gcongr
  intro a b h
  have le : a.1 ≤ b.1 := h.1
  simp only [errors,on]
  have hr := rate_mono (l*k) le
  gcongr

theorem on_le (n t : ℕ) (w : ℝ≥0∞) : online n t w ≤ on n t := by
  have h : ∑ j ∈ range t, ENNReal.ofReal (rate n j) ≤ (t : ℝ≥0∞) * ENNReal.ofReal (rate n t) := by
    refine (sum_le_sum (fun j hj =>
      ENNReal.ofReal_le_ofReal (rate_mono n (mem_range.mp hj).le))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  exact (min_le_right _ _).trans (mul_le_mul h (min_le_right _ _) bot_le bot_le)

theorem amplitudes (x y : ℝ≥0∞) (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    (x ^ (2⁻¹ : ℝ) + 2 * y ^ (2⁻¹ : ℝ)) ^ 2 ≤ 2 * (x + 4*y) := by
  have sq (z : ℝ≥0∞) : (z ^ (2⁻¹ : ℝ)) ^ 2 = z := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have a : x ^ (2⁻¹ : ℝ) ≠ ⊤ := by finiteness
  have b : 2 * y ^ (2⁻¹ : ℝ) ≠ ⊤ := by finiteness
  have total (u v : ℝ≥0∞) (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
      (u+v)^2 ≤ 2*(u^2 + v^2) := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofNat,
      ENNReal.toReal_add hu hv,ENNReal.toReal_add (ENNReal.pow_ne_top hu) (ENNReal.pow_ne_top hv)]
    exact add_sq_le
  simpa only [mul_pow,sq,show (2 : ℝ≥0∞)^2 = 4 by norm_num] using total _ _ a b

variable {l k t u qs : ℕ}

theorem extract_numeric (cap : l*k ≤ 2^45) (hu : u ≤ 2^64) (w v : ℝ≥0∞) :
    (errors l k).extract t w v u ≤ 1/2^402 := by
  have h : ((l*k : ℕ) : ℝ≥0∞) ≤ 2^45 := by exact_mod_cast cap
  have e : (u : ℝ≥0∞) ≤ 2^64 := by exact_mod_cast hu
  apply (ENNReal.toReal_le_toReal (by simp only [errors]; finiteness) (by finiteness)).mp
  simp only [errors,ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_one,
    ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
  have a : ((l*k : ℕ) : ℝ) ≤ 2^45 := by exact_mod_cast cap
  have b : (u : ℝ) ≤ 2^64 := by exact_mod_cast hu
  calc
    _ ≤ 2 * (2:ℝ)^64 * 2^45 / 2^512 := by gcongr
    _ ≤ _ := by norm_num

theorem offline_numeric (hk : k ≤ 23) (ht : t ≤ 2^67) (hqs : qs ≤ 2^64) :
    offline k t qs ≤ 1/2^305 := by
  have h : (t : ℝ) ≤ 2^67 := by exact_mod_cast ht
  have q : ((qs*k : ℕ) : ℝ) ≤ 2^69 := by
    exact_mod_cast ((Nat.mul_le_mul hqs hk).trans (by decide +kernel : 2^64*23 ≤ 2^69))
  unfold offline
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_one,
    ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
  calc
    _ ≤ 2 * (24 * (2:ℝ)^67 * 2^67 * (2^67 / 2^512) + 4 * (2^69 / 2^512)) := by gcongr
    _ ≤ _ := by norm_num

theorem on_numeric {n : ℕ} (ht : t ≤ 2^67) (hn : n ≤ 2^45) : on n t ≤ 1/2^260 := by
  have h : (t : ℝ≥0∞) ≤ 2^67 := by exact_mod_cast ht
  refine (mul_le_mul (mul_le_mul h (HayateRecording.one_step ht hn) bot_le bot_le)
    h bot_le bot_le).trans ?_
  apply le_of_eq
  rw [mul_right_comm,← pow_add,← mul_div_assoc,mul_one,ENNReal.div_eq_div_iff
    (by positivity) (by finiteness) (by positivity) (by finiteness),← pow_add,mul_one]

end
end FormalProof4FHE.HasteBoots.HayateVcErrors
