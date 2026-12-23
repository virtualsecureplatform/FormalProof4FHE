module

public import FormalProof4FHE.TFHE.PBSFinitePasses
public import FormalProof4FHE.TFHE.PBSInterleaved

@[expose] public section

/-!
# Finite-exponent rounding on the two PBS products

All calls on the supported shapes agree with their unrestricted-exponent
counterparts. This includes gradual underflow, separate addition after
a fused complex product, and the final conversion from the biased sum.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

/-- On the biased interval, the fraction field is an integer offset
from 2^52. The right endpoint carries into the next exponent. -/
def rawBits (x : ℝ) : ℤ :=
  0x4330000000000000 + (⌊finiteRound (x+bias)⌋ - 2^52)

def rawConvert (x : ℝ) := rawBits x - 0x4338000000000000

theorem finite_bias {x : ℝ} (h : |x| ≤ 2^51) :
    finiteRound (x + bias) = binary (x + bias) := by
  have h₁ := abs_le.mp h
  have h₂ := biased_range h
  have hr : |binary (x + bias)| < 2^1024 := by
    rw [binary_bias h]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
      (by decide : 53 < 1024))
    exact_mod_cast (show |biasedSum x| ≤ 2^53 by rw [abs_le]; omega)
  have hs : 1 / 2^1022 ≤ |x + bias| := by
    refine (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 1022))).trans (le_trans ?_ (le_abs_self _))
    norm_num [bias]
    linarith
  rw [finiteRound, ite_eq_right (not_le.mpr hr), ite_eq_right (not_lt.mpr hs)]

theorem rawBits_eq {x : ℝ} (h : |x| ≤ 2^51) : rawBits x = biasedBits x := by
  rw [rawBits, finite_bias h, binary_bias h, Int.floor_intCast, biasedBits]

theorem rawBits_value {x : ℝ} (h : |x| ≤ 2^51) :
    positiveNormal (rawBits x) = finiteRound (x + bias) := by
  rw [rawBits_eq h, biased_bits_value h, finite_bias h]

theorem rawConvert_eq {x : ℝ} (h : |x| ≤ 2^51) : rawConvert x = convert x := by
  rw [rawConvert, rawBits_eq h, convert]

/-- Subtraction on 64-bit lanes followed by extraction of the low word. -/
theorem raw_low {x : ℝ} (h : |x| ≤ 2^51) :
    (rawBits x - 0x4338000000000000) % 2^64 % 2^32 = convert x % 2^32 := by
  rw [← rawConvert_eq h, rawConvert]
  omega

namespace Twiddles

variable (t : Twiddles) {p : Params} {d : ℕ}

theorem dot {ι : Type*} {x y a b : ι → ℂ}
    (hx : ∀ i, Lanes 351 69 (x i) (a i)) (hy : ∀ i, Lanes 351 69 (y i) (b i))
    (l : List ι) (hl : l.length ≤ 62) :
    Lanes 702 (141+2*l.length) (t.machine.dot x y l) (t.ideal.dot a b l) := by
  induction l with
  | nil => exact Lanes.zero _ _
  | cons i l ih =>
    have hi := (hx i).cmul (hy i) t (by decide) (by decide)
    rw [Engine.dot,Engine.dot]
    split
    · exact hi.weaken le_rfl (by omega)
    · rw [List.length_cons] at hl ⊢
      have he : 141+2*(l.length+1) = 141+2*l.length + 1 + 1 := by omega
      rw [he]
      exact ((ih (by omega)).add (hi.weaken le_rfl (by omega))).pair t (by decide) (by omega)

theorem single_eq {key mask : Poly} (hk : ∀ j, |(key j:ℝ)| ≤ 1)
    (hm : ∀ j, |(mask j:ℝ)| ≤ 2^31) (j : Index) :
    t.machine.decode (t.machine.single key mask) j =
      t.ideal.decode (t.ideal.single key mask) j := by
  apply t.decode
  intro i
  have h := t.encode (a := key) (fun k => (hk k).trans (by norm_num)) i
  exact ((t.encode hm i).cmul h t (by decide) (by decide)).weaken le_rfl (by decide)

theorem batch_eq {a b : Row p → Poly} (hp : valid p = true) (hd : supportsStockham p d = true)
    (ha : ∀ i j, |(a i j:ℝ)| ≤ maxDigit p) (hb : ∀ i j, |(b i j:ℝ)| ≤ 2^31) (j : Index) :
    t.machine.decode (t.machine.batch a b) j =
      t.ideal.decode (t.ideal.batch a b) j := by
  simp only [supportsStockham,decide_eq_true_eq] at hd
  unfold valid at hp
  obtain ⟨_,_,_,_,_,_,_,_,hl,_⟩ := of_decide_eq_true hp
  have hh : (maxDigit p:ℝ) ≤ 2^31 := by
    have he := (Nat.le_mul_of_pos_left (maxDigit p) (show 0 < 2*p.levels by omega)).trans hd.2.2.2
    exact_mod_cast he.trans (by decide : 1023 ≤ 2^31)
  have hn : (Engine.reversedRows p).length ≤ 62 := by
    simpa [Engine.reversedRows,two_mul] using hd.2.2.1
  apply t.decode
  intro i
  exact (t.dot (fun r => t.encode (a := a r) (fun k => (ha r k).trans hh) i)
    (fun r => t.encode (hb r) i) _ hn).weaken le_rfl (by omega)

def library (p : Params) : Library p where
  mul key mask j := rawConvert (t.machine.decode (t.machine.single key mask) j)
  fused a b j := rawConvert (t.machine.decode (t.machine.batch a b) j)

theorem library_local (hp : valid p = true) (hd : supportsStockham p d = true)
    (conv : Conversion) : Local (t.library p) conv := by
  constructor
  · intro key mask hk hm j
    let q := t.ideal.singleCall p conv key mask j
    have hr := q.range (L := 1) (fun _ => by simpa using hk) (fun _ => hm) (by simp) (by simp)
    change |t.ideal.decode (t.ideal.single key mask) j| ≤ 2^51 at hr
    change Nonempty (Call _ _ _ (rawConvert _) _)
    rw [t.single_eq hk hm,rawConvert_eq hr]
    exact ⟨q⟩
  · intro a b ha hb j
    let q := t.ideal.batchCall conv a b j
    have hn := hd
    simp only [supportsStockham,decide_eq_true_eq] at hn
    have hr := q.range ha hb (by simpa [Row] using hn.2.2.1) (by simpa [Row] using hn.2.2.2)
    change |t.ideal.decode (t.ideal.batch a b) j| ≤ 2^51 at hr
    change Nonempty (Call _ _ _ (rawConvert _) _)
    rw [t.batch_eq hp hd ha hb,rawConvert_eq hr]
    exact ⟨q⟩

theorem accurate (hp : valid p = true) (hd : supportsStockham p d = true) (conv : Conversion) :
    Accurate (t.library p) (1/2^d) conv :=
  (t.library_local hp hd conv).accurate hd

end Twiddles

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
