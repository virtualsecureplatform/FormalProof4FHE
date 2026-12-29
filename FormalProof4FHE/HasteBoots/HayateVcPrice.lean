module
public import FormalProof4FHE.HasteBoots.HayateVcSecurity
public import FormalProof4FHE.HasteBoots.HayateCompiler

@[expose] public section
/-!
# The compiler cost expression with one shared random function

Here l counts positions, k is the path length limit and r counts
protocol rounds. This checks the arithmetic using the errors of the
expanded-path commitment. It does not apply the compiler theorem or
identify a single extraction key with multiple indexed keys.
-/
namespace FormalProof4FHE.HasteBoots.HayateVcPrice

open HayateVcErrors (errors extract_numeric offline_numeric on_numeric)
open HayateMerkle (Allocation charge)
open HayateKnowledge (bits)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

variable {l k r t qV qDec qs nY rMin : ℕ} {eps : ℚ}

theorem cost (cap : l*k ≤ 2^45) (len : k ≤ 23) (he : eps ≤ 1 / ((2^266 : ℕ) : ℚ))
    (hr : r ≤ 2^32) (bits' : 227 ≤ rMin) (ht : t ≤ 2^64) (hV : qV ≤ 2^64)
    (hd : qDec ≤ 2^64) (hs : qs ≤ 2^64) (hY : nY ≤ 2^64) (a : Allocation t) :
    charge (errors l k) eps r t qV qDec qs nY rMin a ≤ ENNReal.ofReal (1 / (2^128 : ℝ)) := by
  have first : (↑(t+r+1 : ℕ) : ℝ≥0∞) ≤ 2^64+2^32+1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add ht hr) 1
  have last : (r : ℝ≥0∞) ≤ 2^32 := by exact_mod_cast hr
  have hv : (qV : ℝ≥0∞) ≤ 2^64 := by exact_mod_cast hV
  have mass := add_le_add (a.fs_le.trans (by exact_mod_cast ht : (t : ℝ≥0∞) ≤ 2^64)) last
  have big : 2^227 ≤ ((2^rMin : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) bits'
  have small : ENNReal.ofReal (eps : ℝ) ≤ 1 / 2^266 := by
    have this : ENNReal.ofReal (eps : ℝ) ≤ ENNReal.ofReal (1 / 2^266) :=
      ENNReal.ofReal_le_ofReal (by
        refine ((Rat.cast_le (K := ℝ)).mpr he).trans ?_
        norm_num)
    simpa only [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^266),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using this
  have sr := add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul' (le_refl (80 : ℝ≥0∞))
    first) mass) small) (ENNReal.div_le_div (mul_le_mul' first last) big)
  have ex := extract_numeric (t := 2*t+1) cap hY a.vc (a.me+2*a.fs+1)
  have off := offline_numeric (t := 2*t+1) len (by omega) hs
  have onl := on_numeric (t := t+1+qV+r+qDec) (by omega) cap
  have com := HayateRecording.com_numeric (t := t+1+r+qV) (by omega) cap
  unfold charge
  dsimp only
  refine (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' le_rfl sr)
    (mul_le_mul' le_rfl ex)) (mul_le_mul' le_rfl off)) (mul_le_mul' le_rfl onl))
    (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hv 2)) com)).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1/2^128)]
  norm_num

theorem pq128_sup (cap : l*k ≤ 2^45) (len : k ≤ 23) (he : eps ≤ 1 / ((2^266 : ℕ) : ℚ))
    (hr : r ≤ 2^32) (bits' : 227 ≤ rMin) (ht : t ≤ 2^64) (hV : qV ≤ 2^64)
    (hd : qDec ≤ 2^64) (hs : qs ≤ 2^64) (hY : nY ≤ 2^64) :
    (⨆ a : Allocation t, charge (errors l k) eps r t qV qDec qs nY rMin a) ≤
      ENNReal.ofReal (1 / (2^128 : ℝ)) :=
  iSup_le (cost cap len he hr bits' ht hV hd hs hY)

variable {M A : Type} {n : ℕ} {bs : List Bool}

def Estimate (v : HayateInteraction.Game M A n bs) (l k : ℕ) :=
  v.verifier.RRBR ∧ v.verifier.rounds ≤ 2^19 ∧
  Fintype.card HayateProfiles.Tape = 2^bits ∧
  ∀ t qV qDec qs nY : ℕ, t ≤ 2^64 → qV ≤ 2^64 → qDec ≤ 2^64 → qs ≤ 2^64 → nY ≤ 2^64 →
    (⨆ u : Allocation t, charge (errors l k) (1 / ((2^266 : ℕ) : ℚ))
      v.verifier.rounds t qV qDec qs nY bits u) ≤ ENNReal.ofReal (1 / (2^128 : ℝ))

theorem estimate {v : HayateInteraction.Game M A n bs} (h : HayateCompiler.Estimate v)
    (cap : l*k ≤ 2^45) (len : k ≤ 23) : Estimate v l k := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro t qV qDec qs nY
  exact pq128_sup cap len le_rfl (h.2.1.trans (by decide))
    (le_trans (by decide) HayateKnowledge.enough)

end
end FormalProof4FHE.HasteBoots.HayateVcPrice
