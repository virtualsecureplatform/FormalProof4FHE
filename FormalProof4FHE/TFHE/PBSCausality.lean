module

public import FormalProof4FHE.TFHE.PBSProgram

@[expose] public section

/-!
# Which sampled words can influence a lookup?

A switching digit is fixed by the original mask. A blind-rotation
weight can depend on all the switching entries, but among the CMUX
errors it can only depend on strictly earlier blocks.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

variable {p : Params} {ι α : Type*}

/-- Equality except for a possibly different value at one coordinate. -/
def SameExcept (x y : ι → α) (k : ι) : Prop := ∀ j, j ≠ k → x j = y j

theorem ksNumber_surj (j : Fin (ksTerms p)) :
    ∃ (i : Fin (switched p)) (r : Fin p.ksRows), ksNumber i r = j := by
  obtain ⟨⟨i,r⟩, h⟩ := (finProdFinEquiv (m := switched p) (n := p.ksRows)).surjective j
  exact ⟨i,r,h⟩

theorem brNumber_surj (j : Fin (brTerms p)) :
    ∃ (i : Fin p.n) (b : Bool) (r : Fin p.levels) (h : Index), brNumber (p := p) i b r h = j := by
  obtain ⟨⟨i,z⟩, hz⟩ := (finProdFinEquiv (m := p.n) (n := width p)).surjective j
  obtain ⟨⟨b,r,h⟩, rfl⟩ := (enumerate p).surjective z
  exact ⟨i,b,r,h,hz⟩

theorem brNumber_lt (i : Fin p.n) (b : Bool) (r : Fin p.levels) (h : Index) :
    (brNumber (p := p) i b r h).val < (i.val+1)*width p := by
  rw [brNumber_val, brIndex, Nat.succ_mul]
  exact Nat.add_lt_add_left (enumerate p (b,r,h)).isLt _

theorem halfStep_pos (hp : valid p = true) : 0 < halfStep p.ksBits := by
  unfold valid at hp
  obtain ⟨_,_,_,_,_,hk,_⟩ := of_decide_eq_true hp
  have h : 2^1 ≤ (2:ℕ)^p.ksBits := Nat.pow_le_pow_right (by decide) hk
  unfold halfStep
  omega

namespace Setup

variable (s : Setup p) (f : Backend p) (center : ℤ) (lut : LUT)
  {x y : Errors p} {k : Fin (brTerms p)}

def switchDigit (j : ℕ) : ℤ :=
  if hj : j < ksTerms p then
    let z := (finProdFinEquiv (m := switched p) (n := p.ksRows)).symm ⟨j,hj⟩
    ksDigit p (s.suffixMask z.1) z.2
  else 0

theorem switchDigit_eq (i : Fin (switched p)) (r : Fin p.ksRows) :
    s.switchDigit (i.val*p.ksRows+r.val) = ksDigit p (s.suffixMask i) r := by
  rw [← ksNumber_val, switchDigit, dite_eq_left (ksNumber i r).isLt]
  simp only [ksNumber, Fin.eta, Equiv.symm_apply_apply]

def pick (hp : valid p = true) (j : ℕ) : Fin (halfStep p.ksBits) :=
  ⟨slot (s.switchDigit j), by
    by_cases h : s.switchDigit j = 0
    · rw [h]; exact halfStep_pos hp
    by_cases hj : j < ksTerms p
    · obtain ⟨i,r,he⟩ := ksNumber_surj (p := p) ⟨j,hj⟩
      have e := congrArg Fin.val he
      rw [ksNumber_val] at e
      change i.val*p.ksRows+r.val = j at e
      rw [← e, switchDigit_eq] at h ⊢
      exact active_slot_lt _ _ _ _ h
    · exact (h (by simp [switchDigit, hj])).elim⟩

theorem address_eq (h : SameExcept x y (some (.inr k))) :
    s.address center x = s.address center y := by
  have hi : s.input center x = s.input center y := by
    simp only [input, h none (by simp)]
  have hr : s.rows x = s.rows y := by
    funext i r j a
    cases a with
    | some a => rfl
    | none =>
      simp only [rows]
      split
      · rw [h _ (by simp)]
      · rfl
  simp only [address, switchedState, hi, hr]

theorem block_eq (h : SameExcept x y (some (.inr k))) (i : Fin p.n)
    (hi : (i.val+1)*width p ≤ k.val) : s.block x i = s.block y i := by
  funext b r
  unfold block
  congr 1
  funext a
  apply h
  simp only [ne_eq, Option.some.injEq, Sum.inr.injEq]
  exact ne_of_lt ((brNumber_lt (p := p) i b r a).trans_le hi)

theorem acc_eq (h : SameExcept x y (some (.inr k))) (j : ℕ) (hj : j ≤ p.n)
    (hk : j*width p ≤ k.val) : s.acc f center x lut j = s.acc f center y lut j := by
  induction j with
  | zero =>
    change firstAcc lut (s.address center x) = firstAcc lut (s.address center y)
    rw [s.address_eq center h]
  | succ j ih =>
    let i : Fin p.n := ⟨j,hj⟩
    have he := ih (by omega) ((Nat.mul_le_mul_right (width p) (Nat.le_succ _)).trans hk)
    rw [s.acc_step f center x lut i, s.acc_step f center y lut i, s.address_eq center h, s.block_eq h i hk]
    rw [show i.val = j from rfl, he]

/-- Signed multiplier of one raw coefficient, indexed by table position. -/
def multiplier (x : Errors p) (j : ℕ) : ℤ :=
  if hj : j < brTerms p then
    let z := (finProdFinEquiv (m := p.n) (n := width p)).symm ⟨j,hj⟩
    let w := (enumerate p).symm z.2
    rowWeight (decompose p.bgBits p.levels (s.diff f center x lut z.1))
      w.1 w.2.1 ((s.address center x).target (z.1.val+1)) w.2.2
  else 0

theorem multiplier_eq (x : Errors p) (i : Fin p.n) (b : Bool) (r : Fin p.levels) (a : Index) :
    s.multiplier f center lut x (brIndex (p := p) i b r a) =
      rowWeight (decompose p.bgBits p.levels (s.diff f center x lut i))
        b r ((s.address center x).target (i.val+1)) a := by
  rw [← brNumber_val, multiplier, dite_eq_left (brNumber (p := p) i b r a).isLt]
  dsimp only
  erw [finProdFinEquiv.symm_apply_apply (i, enumerate p (b,r,a))]
  simp only [Equiv.symm_apply_apply]

theorem multiplier_le (x : Errors p) (j : ℕ) : |(s.multiplier f center lut x j:ℝ)| ≤ maxDigit p := by
  unfold multiplier
  split
  · exact rowWeight_le _ _ _ _ _ _ _
  · simp

theorem predictable (h : SameExcept x y (some (.inr k))) (j : ℕ) (hj : j ≤ k.val) :
    s.multiplier f center lut x j = s.multiplier f center lut y j := by
  obtain ⟨i,b,r,a,he⟩ := brNumber_surj (p := p) ⟨j,hj.trans_lt k.isLt⟩
  have e := congrArg Fin.val he
  rw [brNumber_val] at e
  change brIndex (p := p) i b r a = j at e
  have hk : i.val * width p ≤ k.val := by unfold brIndex at e; omega
  rw [← e, multiplier_eq, multiplier_eq, diff, diff, s.acc_eq f center lut h i.val i.isLt.le hk,
    s.address_eq center h]

end Setup
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
