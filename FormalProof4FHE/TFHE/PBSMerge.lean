module
public import FormalProof4FHE.TFHE.PBSRenewStock
@[expose] public section
/-! Two arbitrary ciphertexts under a shared key. A one-use encryption of
torus zero is added to the left operand. Only the proof uses its plaintext
decomposition and the two input bits. -/
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock)

def zeroSample (r : Fresh) : Cipher :=
  let ct := encrypt s (rightMask (r.2.1,r.1)) false r.2.2.1
  fun i => ct i + if i.isNone then BitVec.ofInt 32 (2^29) else 0

/-- Evaluator interface. The client supplies the one-use zero ciphertext z. -/
def mergeGate (ek : EvalKey) (z x y : Cipher) :=
  evaluate t g ek (fun i => x i + z i) y

def merged (v : Draw) (r : Fresh) (x y : Cipher) :=
  mergeGate t g (prepare t (withRing s (splitMasks v.1).2) v.2.1) (zeroSample s r) x y

def pack (x y : Cipher) := Native.combine (if a then .andGate else .orGate) x y

theorem zero_eq (r : Fresh) (i : Option Index) :
    zeroSample s r i = encrypt s (rightMask (r.2.1,r.1)) a r.2.2.1 i +
      (if i.isNone then BitVec.ofInt 32 (-encodeWord a) else 0) := by
  cases i with
  | some i => rfl
  | none =>
    simp only [zeroSample,encrypt,Gate.bodyWord,Setup.input,Native.cast_mod,
      Option.isNone,ite_true,← BitVec.ofInt_add]
    congr 1
    simp only [encodeWord, Bool.false_eq_true,ite_false]
    ring

theorem pack_eq (x y : Cipher) (i : Option Index) :
    pack a x y i = x i + y i + (if i.isNone then BitVec.ofInt 32 (-encodeWord a) else 0) := by
  cases a <;> cases i <;> simp [pack,Native.combine,Gate.form,encodeWord]

theorem merged_eq (hg : g.form.right = g.form.left) (v : Draw) (r : Fresh) (x y : Cipher) :
    merged t g s v r x y = advance t g a s v r (pack a x y) := by
  have he : Native.combine g (fun i => x i + zeroSample s r i) y =
      Native.combine g (encrypt s (rightMask (r.2.1,r.1)) a r.2.2.1) (pack a x y) := by
    funext i
    simp only [Native.combine,hg,← BitVec.mul_add,zero_eq a,pack_eq]
    have hp (w z u d : High) : w + (z + d) + u = z + (w + u + d) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm d u,
        ← BitVec.add_assoc w z, BitVec.add_comm w z, BitVec.add_assoc,BitVec.add_assoc w]
    rw [hp (x i) _ (y i)]
  unfold merged mergeGate advance evaluate
  rw [he]

theorem phase_res (x : Cipher) :
    Native.phase s x ≡ encodeWord a + residual (readPhase s x) a [ZMOD 2^32] := by
  refine Int.ModEq.trans ?_ (residue a (readPhase s x))
  change _ ≡ ((BitVec.ofInt 32 _).toNat:ℤ) [ZMOD _]
  rw [Native.unsigned]
  exact (Int.emod_emod _ _).symm

def good (x : Cipher) := ¬ outsideAt Wide.lim (readPhase s x) a

theorem magnitude (x : Cipher) (h : good a s x) :
    |residual (readPhase s x) a| ≤ 102261126 := by
  have hw : distance (readPhase s x) a ≤ 102261126 :=
    le_of_not_gt fun hn => h (Or.inr (Or.inr hn))
  rw [← Int.natCast_natAbs]
  exact_mod_cast hw

theorem packed_bound (x y : Cipher) (hx : good a s x) (hy : good b s y) :
    |residual (readPhase s (pack a x y)) b| ≤ 204522252 := by
  have hp : Native.phase s (pack a x y) ≡
      Native.phase s x + Native.phase s y - encodeWord a [ZMOD 2^32] := by
    unfold pack
    have hh := phase_combined s (if a then .andGate else .orGate) x y
    cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true,Gate.form,encodeWord,
      one_mul,neg_mul,sub_eq_add_neg,neg_neg] at hh ⊢ <;> exact hh
  have he := ((phase_res b s (pack a x y)).symm.trans hp).trans
    (((phase_res a s x).add (phase_res b s y)).sub_right (encodeWord a))
  have h₁ := magnitude a s x hx
  have h₂ := magnitude b s y hy
  generalize readPhase s (pack a x y) = w at he ⊢
  generalize residual (readPhase s x) a = e at he h₁
  generalize residual (readPhase s y) b = d at he h₂
  norm_num [residual,roundingError,halfStep,Int.ModEq,abs_le] at he h₁ h₂ ⊢
  omega

/-- No independence between x and y is required. The gate coefficients
are equal and have magnitude at most one for NAND, OR, and AND. -/
theorem merge_bound (hk : FitsKey joint s) (hg : g.form.right = g.form.left)
    (hc : |g.form.right| ≤ 1) (X Y : Draw → Cipher) :
    (law rows).real {u | good a s (X u.2.1) ∧ good b s (Y u.2.1) ∧
      ¬ good (g.truth a b) s (merged t g s u.2.1 (u.1,u.2.2) (X u.2.1) (Y u.2.1))} ≤ rate := by
  let C (v : Draw) := pack a (X v) (Y v)
  refine (measureReal_mono ?_).trans (adaptive t g a b s rows hk hg
    (fun v => feedback (liftCipher (C v))) (fun v => delta g b (readPhase s (C v))))
  rintro u ⟨hx,hy,hout⟩
  constructor
  · unfold delta
    rw [abs_mul]
    exact mul_le_mul hc (packed_bound a b s _ _ hx hy) (abs_nonneg _) (by decide)
  · have h := not_not.mp hout
    rw [merged_eq t g a s hg,advance_eq t g a b s,
      outsideAt_iff _ _ (by decide : 8 < Wide.lim.d)] at h
    simpa only [Wide.lim,Nat.cast_ofNat] using! h

theorem triple_rate : 3 * rate ≤ 1/2^40 := by norm_num [rate]
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
