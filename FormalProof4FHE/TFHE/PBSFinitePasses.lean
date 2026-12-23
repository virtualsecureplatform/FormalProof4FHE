module

public import FormalProof4FHE.TFHE.PBSGrid
public import FormalProof4FHE.TFHE.PBSRadix

@[expose] public section

/-!
# The exponent range through a 512-point interleaved Stockham transform

In each pass a quarter-turn table entry may cost 107 fractional bits
instead of 61. All paths through such an entry feed the zero twiddle
of the following radix-four passes. A single reserve of 46 bits thus
suffices for the entire transform.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

variable {n q d s : ℕ} {w : ℤ} {a b : ℂ}

theorem Lanes.rotate (h : Lanes d s a b) (r : ℂ)
    (hr : r = Complex.I ∨ r = -Complex.I ∨ r = -1) (m : ℕ) :
    Lanes d s (r^m*a) (r^m*b) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ', mul_assoc, mul_assoc]
    rcases hr with rfl|rfl|rfl
    · exact ih.I_mul
    · simpa only [neg_mul] using ih.I_mul.neg
    · simpa only [neg_one_mul] using ih.neg

theorem Lanes.byRoot (h : Lanes d s a b) (hw : Stride w 4) (m : Fin 4) :
    Lanes d s (turn (w*m.val)*a) (turn (w*m.val)*b) := by
  rw [phase_pow]
  exact h.rotate _ (hw.quarter.imp_right Or.inl) _

theorem Lanes.byRootSq (h : Lanes d s a b) (hw : Stride w 4) (m : Fin 4) :
    Lanes d s (turn (w*m.val)^2*a) (turn (w*m.val)^2*b) := by
  rw [pow_two, mul_assoc, mul_assoc]
  exact (h.byRoot hw m).byRoot hw m

/-- The reserve is needed only on lanes with no further nonzero
radix-four twiddles. -/
def reserve (n j : ℕ) := if n = 2 ∨ j % (n/4) = 0 then 46 else 0

theorem reserve_le (n j : ℕ) : reserve n j ≤ 46 := by unfold reserve; split <;> decide

def PassSize (q : ℕ) := q = 128 ∨ q = 32 ∨ q = 8 ∨ q = 2

theorem reserve_step (hq : PassSize q) (hw : Stride w (4*q)) :
    ∀ (m : Fin 4) (j : Fin q),
      (if j.val = 0 then 46 else 0) + trigBits (w*m.val*j.val) ≤ 61 + reserve q j.val := by
  rcases hq with rfl|rfl|rfl|rfl <;> norm_num [Stride] at hw
  · have : w = 4 ∨ w = -4 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  · have : w = 16 ∨ w = -16 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  · have : w = 64 ∨ w = -64 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  · have : w = 256 ∨ w = -256 := by omega
    rcases this with rfl|rfl <;> decide +kernel

def State (d s : ℕ) (x y : Vec n) : Prop := ∀ i, Lanes (d + reserve n i.val) s (x i) (y i)

theorem State.block_lanes {x y : Vec (4*q)} (h : State d s x y) (j : Fin q) (i : Fin 4) :
    Lanes (d + if j.val = 0 then 46 else 0) s (block x j i) (block y j i) := by
  have hi := h (finProdFinEquiv (i,j))
  have hq : 4*q ≠ 2 := by omega
  have hd : 4*q/4 = q := by omega
  simpa only [block, reserve, hq, false_or, hd, finProdFinEquiv_apply_val,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt] using hi

namespace Twiddles

variable (t : Twiddles)

theorem four {x y : Vec 4} (h : ∀ i, Lanes d s (x i) (y i)) (hw : Stride w 4)
    (hd : d ≤ 1074) (hs : s+4 ≤ 1022) (m : Fin 4) :
    Lanes d (s+4) (t.machine.four w x m) (t.ideal.four w y m) := by
  have ha := ((h 0).add ((h 2).byRootSq hw m)).pair t hd (by omega)
  have hb := ((h 1).add ((h 3).byRootSq hw m)).pair t hd (by omega)
  exact (ha.add (hb.byRoot hw m)).pair t hd (by omega)

theorem radix4 {x y : Vec (4*q)} (h : State d s x y) (hq : PassSize q) (hw : Stride w (4*q))
    (hd : d+107 ≤ 1074) (hs : s+8 ≤ 1022) (m : Fin 4) :
    State (d+61) (s+8) (t.machine.radix4 w x m) (t.ideal.radix4 w y m) := by
  intro j
  have hk := reserve_step hq hw m j
  have ht := reserve_le q j.val
  have hf := t.four (h.block_lanes j) hw.flip (by omega) (by omega) m
  unfold Engine.radix4
  dsimp only
  split
  · exact hf.weaken (by omega) (by omega)
  · exact (hf.cmul (t.lanes (w*m.val*j.val)) t (by omega) (by omega)).weaken (by omega) (by omega)

theorem last {x y : Vec (2*1)} (h : State d s x y) (hw : Stride w (2*1))
    (hd : d+46 ≤ 1074) (hs : s+2 ≤ 1022) (k : Fin (2*1)) :
    Lanes (d+46) (s+2) (t.machine.last w x k) (t.ideal.last w y k) := by
  obtain ⟨⟨m,j⟩,rfl⟩ := (dest 2 1).surjective k
  have hb (i : Fin 2) : Lanes (d+46) s (block x j i) (block y j i) :=
    (h (finProdFinEquiv (i,j))).weaken (Nat.add_le_add_left (reserve_le _ _) _) le_rfl
  have hn := (hb 1).rotate (turn w) (.inr (.inr hw.half)) m.val
  rw [← phase_pow] at hn
  simp only [Engine.last, Equiv.symm_apply_apply, Engine.radix2]
  exact ((hb 0).add hn).pair t hd (by omega)

/-- Four radix-four passes and the final radix-two pass. -/
theorem passes {x y : Packed} (h : State d s x y) (hw : Stride w 512)
    (hd : d+290 ≤ 1074) (hs : s+34 ≤ 1022) (k : Half) :
    Lanes (d+290) (s+34) (t.machine.passes w x k) (t.ideal.passes w y k) := by
  let i := (dest 4 128).symm k
  let j := (dest 4 32).symm i.2
  let l := (dest 4 8).symm j.2
  let m := (dest 4 2).symm l.2
  have h₁ := t.radix4 (q := 128) h (.inl rfl) hw (by omega) (by omega) i.1
  have w₁ : Stride (w*4) 128 := Stride.factor (r := 4) hw
  have h₂ := t.radix4 (q := 32) h₁ (.inr (.inl rfl)) w₁ (by omega) (by omega) j.1
  have w₂ : Stride (w*4*4) 32 := Stride.factor (r := 4) w₁
  have h₃ := t.radix4 (q := 8) h₂ (.inr (.inr (.inl rfl))) w₂ (by omega) (by omega) l.1
  have w₃ : Stride (w*4*4*4) 8 := Stride.factor (r := 4) w₂
  have h₄ := t.radix4 (q := 2) h₃ (.inr (.inr (.inr rfl))) w₃ hd (by omega) m.1
  have w₄ : Stride (w*4*4*4*4) 2 := Stride.factor (r := 4) w₃
  exact t.last h₄ w₄ hd hs m.2

theorem packed {a : Poly} (ha : ∀ j, |(a j:ℝ)| ≤ 2^31) (j : Half) :
    Lanes 0 31 (pack a j) (pack a j) := by
  have h (i : Index) : Lane 0 31 (a i:ℝ) := ⟨⟨a i, by simp⟩,ha i⟩
  refine ⟨rfl,?_,?_⟩
  · simpa [pack] using h (Fin.castAdd 512 j)
  · simpa [pack] using h (Fin.natAdd 512 j)

theorem encode {a : Poly} (ha : ∀ j, |(a j:ℝ)| ≤ 2^31) (j : Half) :
    Lanes 351 69 (t.machine.encode a j) (t.ideal.encode a j) := by
  refine t.passes (d := 61) (s := 35) ?_ (by unfold Stride; decide) (by decide) (by decide) j
  intro i
  have he : trigBits i.val = 61 := by unfold trigBits; split <;> omega
  have hi := t.lanes i.val
  rw [he] at hi
  exact ((packed ha i).cmul hi t (by decide) (by decide)).weaken (by omega) le_rfl

theorem decode {x y : Packed} (h : ∀ i, Lanes 702 265 (x i) (y i)) (j : Index) :
    t.machine.decode x j = t.ideal.decode y j := by
  have h₀ : State 702 265 x y := fun i => (h i).weaken (by omega) le_rfl
  have hp := t.passes h₀ (w := -4) (by unfold Stride; decide) (by decide) (by decide) (index j)
  have he : trigBits (-(index j).val : ℤ) = 61 := by
    have := (index j).isLt
    unfold trigBits
    split <;> omega
  have hi := t.lanes (-(index j).val : ℤ)
  rw [he] at hi
  exact congrArg (unpack j) (hp.cmul hi.scaled t (by decide) (by decide)).eq

end Twiddles

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
