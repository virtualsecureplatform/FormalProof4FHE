module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupServices
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedReturn

@[expose] public section
/-! Projected verification for either role is independent of all weights outside the selected slice. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open NativeTranscript (utf8)
open Parameters (limb)
variable (H : Bytes → Digest)
variable (a b : Setup) (api : Backend) (f : Feed) (arg : Rust.Public) (pf : Rust.Proof)

def six (w0 : Weights Goldilocks 0)
    (w1 : Weights Goldilocks 1)
    (w2 : Weights Goldilocks 2)
    (w3 : Weights Goldilocks 3)
    (w4 : Weights Goldilocks 4)
    (w5 : Weights Goldilocks 5) : Setup
  | 0 => w0
  | 1 => w1
  | 2 => w2
  | 3 => w3
  | 4 => w4
  | 5 => w5

theorem expand : six (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = a := by
  funext i
  fin_cases i <;> rfl

def agrees (role : Bool) := ∀ i ∈ indices role, a i = b i

theorem only_tail (u v : SetupTail) (h : u arg.role = v arg.role) :
    Rust.verify api f u arg pf a = Rust.verify api f v arg pf a := by
  simp only [Rust.verify,Rust.verifyAt,Rust.launch,Rust.beginAt,h]

theorem scoped_code (u : SetupTail) (ok : agrees a b arg.role) :
    Rust.verify api f u arg pf a = Rust.verify api f u arg pf b := by
  cases arg with
  | mk role mode root weights targets =>
    cases role
    · have h₀ := ok 0 (by simp [indices])
      have h₁ := ok 1 (by simp [indices])
      rw [← expand a,← expand b,h₀,h₁]
      simp only [Rust.verify,Bool.false_eq_true,↓reduceIte]
      rfl
    · have h₂ := ok 2 (by simp [indices])
      have h₃ := ok 3 (by simp [indices])
      have h₄ := ok 4 (by simp [indices])
      have h₅ := ok 5 (by simp [indices])
      rw [← expand a,← expand b,h₂,h₃,h₄,h₅]
      simp only [Rust.verify,↓reduceIte]
      rfl

theorem scope (ok : agrees a b arg.role) :
    Rust.verify api f (Parameters.tail a) arg pf a =
      Rust.verify api f (Parameters.tail b) arg pf b := by
  refine (scoped_code a b api f arg pf _ ok).trans (only_tail b api f arg pf _ _ ?_)
  cases arg with
  | mk role mode root weights targets =>
    cases role
    · have h₀ := ok 0 (by simp [indices])
      have h₁ := ok 1 (by simp [indices])
      rw [← expand a,← expand b,h₀,h₁]
      rfl
    · have h₂ := ok 2 (by simp [indices])
      have h₃ := ok 3 (by simp [indices])
      have h₄ := ok 4 (by simp [indices])
      have h₅ := ok 5 (by simp [indices])
      rw [← expand a,← expand b,h₂,h₃,h₄,h₅]
      rfl

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
