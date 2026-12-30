module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteView

@[expose] public section
/-! Retain the measured submission exactly when the real
single-oracle execution accepts. On accepting paths the cost bound ensures
that the second pass has finished as well. -/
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

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateProbeFinding (Rule)
open HayateDatabase (cache)
open HayateAverage (mean)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}
open HayateClean (Work)
open HayateWide (Reads)
open HayateWire (contents)

namespace Single

open HayateWide.Reversible (Circuit probability Realized)
variable {L : ℕ} {R : Type}

namespace Extraction
open HayateWave (Wave cut mass)

variable (rest : SetupTail) (extra : Extra) (submit : Output L R → Option (Decoded a))


abbrev Ticket (L : ℕ) (R : Type) := Option (Output L R × Receipt)

def success (t : Table L) (z : Output L R) :=
  ∃ pf s, submit z = some pf ∧
    pf.verify ((reader L extra).api t) ((reader L extra).coins t) rest = .done s

def issue (z : Output L R) : Reads (Address L) Response (Ticket L R) :=
  let I := reader L extra
  match submit z with
  | none => .done none
  | some pf =>
    (I.verifier rest pf).bind fun out =>
      match out with
      | .done s => (I.capture s).bind fun r => .done (some (z,r))
      | _ => .done none

def finish (t : Table L) (z : Output L R) :=
  HayateWide.Reversible.report none ((issue rest extra submit z).run t (.inl 0) 23611)

theorem issued {t : Table L} {z : Output L R} {pf : Decoded a} {s : Cursor}
    (sent : submit z = some pf)
    (pass : pf.verify ((reader L extra).api t) ((reader L extra).coins t) rest = .done s) :
    let I := reader L extra
    ∃ r, finish rest extra submit t z = some (z,r) ∧ r.cursor = s ∧
      EqualOn (I.hash t) r.hash s.queries := by
  let I := reader L extra
  have cost := I.accepted_cost pass
  have bound := (verify_cost pass).1
  obtain ⟨eq,same,cap⟩ := I.capture_ok s t
  refine ⟨(I.capture s).result t,?_,eq,same⟩
  have le : (issue rest extra submit z).cost t ≤ 23611 := by
    simp only [issue,sent,Reads.cost_bind,Access.verify,pass,Reads.cost,
      Nat.add_zero]
    exact Nat.add_le_add cost (cap.trans bound)
  rw [finish,Reads.finished _ _ _ le]
  simp only [HayateWide.Reversible.report,issue,sent,Reads.result_bind,Access.verify,pass,Reads.result]
  rfl

theorem reports {t : Table L} {z y : Output L R} {r : Receipt}
    (seen : finish rest extra submit t z = some (y,r)) :
    y = z ∧ success rest extra submit t z := by
  have eq := (Reads.invariant t (.inl 0) (issue rest extra submit z) 23611).1
  have actual : (issue rest extra submit z).result t = some (y,r) := by
    rw [← eq]
    unfold finish at seen
    generalize (issue rest extra submit z).run t (.inl 0) 23611 = st at seen ⊢
    cases st with
    | done => exact seen
    | ask => cases seen
  unfold issue at actual
  cases sent : submit z with
  | none => simp [sent,Reads.result] at actual
  | some pf =>
    cases h : pf.verify ((reader L extra).api t) ((reader L extra).coins t) rest with
    | dry | reject => simp [sent,Reads.result,Access.verify,h] at actual
    | done s =>
      simp only [sent,Reads.result_bind,Access.verify,h,Reads.result,Option.some.injEq,
        Prod.mk.injEq] at actual
      exact ⟨actual.1.symm,pf,s,sent,h⟩

def shown (check : Output L R → Prop) (r : Ticket L R) :=
  ∃ z v, r = some (z,v) ∧ check z

theorem faithful (check : Output L R → Prop) (t : Table L) (z : Output L R) :
    shown check (finish rest extra submit t z) ↔ success rest extra submit t z ∧ check z := by
  constructor
  · rintro ⟨y,r,h,ok⟩
    obtain ⟨rfl,pass⟩ := reports rest extra submit h
    exact ⟨pass,ok⟩
  · rintro ⟨⟨pf,s,sent,pass⟩,ok⟩
    obtain ⟨r,h,_⟩ := issued rest extra submit sent pass
    exact ⟨z,r,h,ok⟩

end Extraction

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
