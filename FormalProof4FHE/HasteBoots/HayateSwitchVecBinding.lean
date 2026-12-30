module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecOriginal

@[expose] public section
/-! Binding at the submitted-vector and byte interface. The output
can name its own original row-major message, weights, role and proof.
The bad event is evaluated using the full setup file and the unrestricted
oracle and contains no receipt condition. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}
open InputIndexedOracle (World law)
open Single (Output)
open Single.Xof (Prover Event fresh)
variable {L k j : ℕ} {R : Type} [Fintype R] [DecidableEq R]

variable (msg : List Raw) (req : Request)

def invalid (a : Setup) (w : World) (s : Cursor) :=
  let api := backend (Single.Xof.hash w)
  rightSize msg req.statement ∧ execute w (Parameters.file a) req = .done s ∧
  anchored api msg req.statement a ∧
  ∃ pf, req.proof.fields = some pf ∧
    ¬correct api (Single.Xof.feed w) (Parameters.tail a) msg req.statement pf a

def asCase (a : Setup) : Option (Honest.Case a) :=
  if rightSize msg req.statement then (req.packet a).map (attach msg) else none

theorem invalid_iff (a : Setup) (w : World) (s : Cursor) :
    invalid msg req a w s ↔
      ∃ c, asCase msg req a = some c ∧ Single.Xof.incorrect w c s := by
  let api := backend (Single.Xof.hash w)
  simp only [invalid,accepts,asCase,Request.packet]
  cases h : req.proof.fields with
  | none => simp
  | some pf =>
    simp only [Option.bind_some,Option.some.injEq]
    cases eq : submit a req.statement pf with
    | none => simp
    | some out =>
      obtain ⟨root,truth⟩ := linking api (Single.Xof.feed w) (Parameters.tail a)
        msg req.statement pf eq
      by_cases size : rightSize msg req.statement
      · simp [size,Single.Xof.incorrect,sameProof]
        rw [← root,← truth]
        exact fun _ => Iff.rfl
      simp [size]

abbrev Submissions (L : ℕ) (R : Type) := Setup → Output L R → Option (List Raw × Request)

variable (prover : Setup → Prover L k R) (send : Submissions L R)

def bad : Event L R :=
  fun a w z => ∃ msg req s, send a z = some (msg,req) ∧ invalid msg req a w s

def liftCase (a : Setup) (z : Output L R) : Option (Honest.Case a) :=
  (send a z).bind fun (msg,req) => asCase msg req a

omit [Fintype R] [DecidableEq R] in
theorem bad_eq : bad send = Single.Xof.wrong (liftCase send) := by
  funext a w z
  apply propext
  simp only [bad,liftCase,Single.Xof.wrong,invalid_iff,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨msg,req,s,h,c,hc,ok⟩
    exact ⟨c,s,⟨(msg,req),h,hc⟩,ok⟩
  rintro ⟨c,s,⟨⟨msg,req⟩,h,hc⟩,ok⟩
  exact ⟨msg,req,s,h,c,hc,ok⟩

theorem binding (le : j ≤ 2^64) : fresh prover (bad send) j ≤ 1 / (2:ℝ)^129 := by
  rw [bad_eq]
  exact Single.Xof.fresh_binding prover _ le

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
