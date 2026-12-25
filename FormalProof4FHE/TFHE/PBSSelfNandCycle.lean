module
public import FormalProof4FHE.TFHE.PBSTiltWord
public import FormalProof4FHE.TFHE.PBSHistoryOrbit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

open Words Words.Native Words.Fourier.Stockham Projected Triple.Dormant
noncomputable section

namespace Circuit.SelfNandCycle

/-- The state includes the expected bit so a repeated ciphertext alone
does not count as a repeated state. The evaluation key stays fixed. -/
def orbit (t : Twiddles) (ek : EvalKey) (input : Cipher) (bit : Bool) :
    ℕ → Cipher × Bool
  | 0 => (input, bit)
  | n+1 =>
    let (x, b) := orbit t ek input bit n
    (evaluate t .nand ek x x, Gate.nand.truth b b)

theorem head (t : Twiddles) (ek : EvalKey) (input : ℕ → Cipher) (bits : ℕ → Bool)
    (n : ℕ) :
    orbit t ek (input 0) (bits 0) n =
      (Circuit.execute t ek input (chain n) 0, Circuit.logic bits (chain n) 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, ih]
    rfl

theorem register (t : Twiddles) (ek : EvalKey) (input : ℕ → Cipher) (bits : ℕ → Bool)
    {k m : ℕ} (h : k ≤ m) :
    (Circuit.execute t ek input (chain m) k, Circuit.logic bits (chain m) k) =
      orbit t ek (input 0) (bits 0) (m - k) := by
  induction k generalizing m with
  | zero =>
    rw [Nat.sub_zero, head]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.succ_sub_succ, ← ih (Nat.le_of_succ_le_succ h), chain_step]
      rfl

theorem shift (t : Twiddles) (ek : EvalKey) (input : Cipher) (bit : Bool)
    {i j : ℕ} (h : orbit t ek input bit i = orbit t ek input bit j) (k : ℕ) :
    orbit t ek input bit (i+k) = orbit t ek input bit (j+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, orbit, orbit, ih]

/-- If a checked prefix repeats a state, all later gates satisfy the same
word-level correctness predicate. The input at step zero can be unchecked. -/
theorem all_of_repeat (t : Twiddles) (ek : EvalKey) (input : Cipher) (bit : Bool)
    (s : Setup stock) (d : ℕ) {i j : ℕ} (hij : i < j)
    (he : orbit t ek input bit i = orbit t ek input bit j)
    (hs : ∀ n, 0 < n → n ≤ j → Tilt.wordOK d s
      (orbit t ek input bit n).1 (orbit t ek input bit n).2) :
    ∀ n, 0 < n → Tilt.wordOK d s
      (orbit t ek input bit n).1 (orbit t ek input bit n).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hj : n ≤ j
    · exact hs n hn hj
    · have hr := shift t ek input bit he (n-j)
      rw [Nat.add_sub_of_le (by omega : j ≤ n)] at hr
      rw [← hr]
      exact ih (i + (n - j)) (by omega) (by omega)

/-- The prepared evaluation key corresponding to a sample in `wires`. -/
def sampleKey (t : Twiddles) (s : Setup stock) (w : Sample) : EvalKey :=
  prepare t (key (withRing s w.1) w.2.1) w.2.2

/-- The concrete self-NAND `(Cipher × Bool)` orbit realized by sample `v`. -/
def sampleOrbit {p : ℕ} (bits : Fin (p+1) → Bool) (t : Twiddles) (v : Batch (p+1)) :
    ℕ → Cipher × Bool :=
  orbit t (sampleKey t (secret v.1) v.2.2)
    (Circuit.inputs bits v.1 v.2.1 0) (Shared.Circuit.source bits 0)

/-- A state repetition within a non-failing prefix rules out word-level failure
for every self-NAND chain length under the same sample. -/
theorem no_failure_of_repeat {p : ℕ} (bits : Fin (p+1) → Bool) (t : Twiddles)
    (d : ℕ) (v : Batch (p+1)) {i j : ℕ} (hij : i < j)
    (he : sampleOrbit bits t v i = sampleOrbit bits t v j)
    (hf : ¬ Tilt.failure bits t d (chain j) v) (m : ℕ) :
    ¬ Tilt.failure bits t d (chain m) v := by
  let ek := sampleKey t (secret v.1) v.2.2
  let inp := Circuit.inputs bits v.1 v.2.1
  let src := Shared.Circuit.source bits
  have hwires (os : List Op) (k : ℕ) :
      wires (secret v.1) t inp os v.2.2 k = Circuit.execute t ek inp os k := rfl
  have hall := all_of_repeat t ek (inp 0) (src 0) (secret v.1) d hij he fun n hn hnj => by
    have hk : j - n < (chain j).length := by rw [chain, List.length_replicate]; omega
    have hw : Tilt.wordOK d (secret v.1) (wires (secret v.1) t inp (chain j) v.2.2 (j - n))
        (Circuit.logic src (chain j) (j - n)) :=
      not_not.mp fun hbad => hf ⟨j - n, hk, hbad⟩
    have hr := register t ek inp src (Nat.sub_le j n)
    rw [Nat.sub_sub_self hnj] at hr
    rw [hwires] at hw
    simpa only [← hr] using hw
  rintro ⟨k, hk, hbad⟩
  rw [chain, List.length_replicate] at hk
  have hr := register t ek inp src (Nat.le_of_lt hk)
  apply hbad
  have hm := hall (m - k) (by omega)
  rw [← hr, ← hwires] at hm
  exact hm

end Circuit.SelfNandCycle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
