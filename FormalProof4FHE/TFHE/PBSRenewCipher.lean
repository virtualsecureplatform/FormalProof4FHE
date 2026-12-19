module
public import FormalProof4FHE.TFHE.PBSRenewChain
@[expose] public section
/-! Connect phase feedback to the extracted, 1025-word ciphertext. -/
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (y : Gate.Mask stock) (v : Draw)

def errorWord (u : Stored) : Word :=
  (BitVec.ofInt 32 (residual (extracted s.highKey u) b)).toFin

theorem residue (w : Word) :
    (w.val : ℤ) ≡ encodeWord b + residual w b [ZMOD 2^32] := by
  norm_num [Int.ModEq,residual,roundingError,halfStep]
  omega

theorem recover (u : Stored) :
    encrypt s (feedback u) b (errorWord b s u) = extractCipher u := by
  funext k
  cases k with
  | some i =>
    by_cases h : i.val < copied stock
    · let j : Fin (copied stock) := ⟨i.val,h⟩
      have hi : front admissible j = i := Fin.ext rfl
      conv_lhs => rw [← hi,encrypt_front]
      simp only [feedback,hi,toInt_word]
    · let j : Suffix := ⟨i.val-copied stock, by unfold switched; omega⟩
      have hi : rear j = i := by apply Fin.ext; simp only [rear,j]; omega
      conv_lhs => rw [← hi,encrypt_rear]
      simp only [feedback,hi,toInt_word]
  | none =>
    let r := errorWord b s u
    have hr : (r.val:ℤ) ≡ residual (extracted s.highKey u) b [ZMOD 2^32] := by
      change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD _]
      rw [Native.unsigned]
      exact Int.emod_emod _ _
    have hp := (extract_phase s u).trans ((residue b _).trans (hr.symm.add_left _))
    have hb := Native.input_body s admissible (extractCipher u) hp
      (x := (0 : Errors stock)) rfl
    simp only [Setup.input,Pi.zero_apply,add_zero] at hb
    change BitVec.ofInt 32 (Gate.bodyWord s (feedback u) b r.val) = _
    rw [show Gate.bodyWord s (feedback u) b r.val = ((extractCipher u none).toNat:ℤ) from hb,
      toInt_word]

theorem first_eq :
    run t g a b s y v.1 v.2 = extractCipher (acc t g a b s y 0 true v) := by
  rw [run_eq, Native.accumulator_eq _ _ admissible (by decide +kernel) (by decide +kernel),
    ← (t.library stock).accumulator_eq _ admissible (accuracy t) Projected.allowance,
    Numerical.accumulator_eq,acc,add_zero]
  rfl

theorem shifted (u : Stored) :
    let r := errorWord b s u
    let e := g.form.right * residual (extracted s.highKey u) b
    let w : Samples := (v.2.1,v.2.2.1,r)
    s.input (g.center a b) (values (assemble g w)) =
      s.input (g.center a b + e) (values (single g v.2)) := by
  intro r e w
  have hr : (r.val:ℤ) ≡ residual (extracted s.highKey u) b [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD _]
    rw [Native.unsigned]
    exact Int.emod_emod _ _
  have hz : (toWord 32 0).val = 0 := by simp [toWord,sampleWord,integerPart]
  have h₁ := mix_mod g (v.2.2.1,r)
  have h₂ := mix_mod g (v.2.2.1,toWord 32 0)
  simp only [hz,Nat.cast_zero,mul_zero,add_zero] at h₂
  have he : (g.center a b + values (assemble g w) none) ≡
      g.center a b + e + values (single g v.2) none [ZMOD 2^32] := by
    rw [add_right_comm (g.center a b) e, add_assoc]
    exact (h₁.trans (h₂.symm.add (hr.mul_left _))).add_left _
  unfold Setup.input
  rw [show (g.center a b + values (assemble g w) none +
      (∑ i, s.suffixKey i * s.suffixMask i) + (∑ i, s.prefixKey i * s.prefixMask i)) % 2^32 =
    (g.center a b + e + values (single g v.2) none +
      (∑ i, s.suffixKey i * s.suffixMask i) + (∑ i, s.prefixKey i * s.prefixMask i)) % 2^32 from
      (he.add_right _).add_right _]

def second (ct : Cipher) :=
  evaluate t g (prepare t (withRing s (splitMasks v.1).2) v.2.1)
    (encrypt s (leftMask s (splitMasks v.1).1) a v.2.2.1) ct

theorem second_eq (u : Stored) :
    second t g a s v (extractCipher u) =
      extractCipher (acc t g a b s (feedback u)
        (g.form.right * residual (extracted s.highKey u) b) false v) := by
  let r := errorWord b s u
  let w : Samples := (v.2.1,v.2.2.1,r)
  let z := drawSetup g s (feedback u) v.1
  rw [← recover b s u]
  change run t g a b s (feedback u) v.1 w = _
  rw [run_eq, Native.accumulator_eq _ _ admissible (by decide +kernel) (by decide +kernel),
    ← (t.library stock).accumulator_eq _ admissible (accuracy t) Projected.allowance,
    Numerical.accumulator_eq,acc]
  have hs := shifted g a b z v u
  change (drawSetup g s (feedback u) v.1).input (g.center a b) (values (assemble g w)) =
    (drawSetup g s (feedback u) v.1).input (g.center a b + g.form.right * residual (extracted s.highKey u) b) (values (tape g false v.2)) at hs
  simp only [Setup.acc,Setup.address,Setup.switchedState,hs]
  rfl

def readPhase (ct : Cipher) : Word := (BitVec.ofInt 32 (Native.phase s ct)).toFin

theorem read_extract (u : Stored) :
    readPhase s (extractCipher u) = extracted s.highKey u := by
  apply Fin.ext
  change (BitVec.ofInt 32 _).toNat = _
  apply Int.ofNat_injective
  exact (Native.unsigned 32 _).trans (Eq.trans (Native.extract_phase s u)
    (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (extracted s.highKey u).isLt)))

theorem outside_eq (w : Word) (bit : Bool) :
    outside44 w bit ↔ ¬ Within w.val (encodeWord bit) (1/44) := by
  simpa only [outsideAt, joint, Nat.cast_ofNat, Limits.maxDistance, outside44,
    show ((2:ℕ)^32-1)/44 = 97612893 by decide] using
    outsideAt_iff w bit (l := joint) (by decide)

variable (f : Gate) (c : Bool)

/-- Direct two-stage circuit, feeding the first TLWE to the right input
of the second gate. The left input is a fresh encryption of c. -/
def circuitBad (w : ChainDraw) : Prop :=
  let z := baseSetup w.1
  let ct := run t f a b z (rightMask w.2.1.1) w.2.2.1.1 w.2.2.1.2
  outside44 (readPhase z ct) (f.truth a b) ∨
    outside44 (readPhase z (second t g c (replaceMasks z (baseSetup w.2.1.2)) w.2.2.2 ct)) (g.truth c (f.truth a b))

theorem circuit_iff (w : ChainDraw) :
    circuitBad t g a b f c w ↔ failed t g a b f c w := by
  unfold circuitBad
  dsimp only
  rw [first_eq,second_eq t g c (f.truth a b),read_extract,read_extract,outside_eq,outside_eq]
  rfl

/-- A single 2^-40 budget covers both outputs of a consecutive pair. -/
theorem circuit40 (rows : RowLaws stock) :
    (chainLaw rows).real (Set.ofPred (circuitBad t g a b f c)) ≤ 1/2^40 := by
  have he : circuitBad t g a b f c = failed t g a b f c :=
    funext fun w => propext (circuit_iff t g a b f c w)
  rw [he]
  exact sampled40 t g a b rows f c
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
