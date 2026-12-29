module
public import FormalProof4FHE.HasteBoots.HayateWireFrames
public import FormalProof4FHE.HasteBoots.HayateProfileResult

@[expose] public section
/-!
# A packet decoder for public NAND programs

The packet supplies the gate ciphertexts and handoffs. The program,
its inputs, evaluation key, output selectors and expected ciphertexts
are fixed separately. The decoder computes the claim on these inputs.
-/
namespace FormalProof4FHE.HasteBoots.HayateWirePacket

open HayateWireSelectors (Program)
open HayateStatementWords (Key Cipher)
open HayateFrameCheck (GateIO)
open HayateTransform (Pair)
open HayateCircuit (Claim)
open HayateOnce (Proof)
open HayateObserved (Packet)
open HayateSecurity (fails)
open HayateExtractor (recover)
open HayateCommands (Mode)
open HayateReference (finish)
open HayateProfileResult (report)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21500

structure Data (P P' : Type) (prof : Protocol16BlowupProfile) (r k : ℕ) where
  wires : Fin k → Cipher
  handoff : Fin k → Pair
  proof : Option (Proof P P' prof r k)

variable {i k o r : ℕ} {S P P' : Type} {prof : Protocol16BlowupProfile}
    (prog : Program i k o) (key : Key) (fallback : Claim k)
    (load : S → Data P P' prof r k) (verify : S → Prop)

def decision (s : S) := verify s ∧ prog.check (load s).wires = true

def packet : Packet S P P' prof r k := fun s =>
  let t := load s
  if h : prog.Valid then ((prog.submit h key t.wires t.handoff).batch,t.proof)
  else (fallback,none)

def bad : Option (Mode S) → Prop
  | some (.ready _ s) => ∀ h : prog.Valid,
    let sub := prog.submit h key (load s).wires (load s).handoff
    sub.wrong ∨ recover sub.batch = none
  | _ => False

theorem reject (h : ¬ prog.Valid) (s : S) : ¬ decision prog load verify s := by
  simp [decision,Program.check,h]

theorem data (s : S) (ok : decision prog load verify s) :
    ∃ h : prog.Valid, let t := load s
      let sub := prog.submit h key t.wires t.handoff
      sub.matched ∧ packet prog key fallback load s = (sub.batch,t.proof) := by
  obtain ⟨h,m⟩ := (prog.matched key (load s).wires (load s).handoff).mp ok.2
  exact ⟨h,m,by simp only [packet,dite_eq_left h]⟩

theorem breach (z : Option (Mode S)) (ok : finish (decision prog load verify) z)
    (error : bad prog key load z) :
    fails (report fallback (packet prog key fallback load) z) := by
  rcases z with _|(_|_) <;> try exact False.elim ok
  rename_i s
  obtain ⟨h,m,eq⟩ := data prog key fallback load verify s ok
  change fails (packet prog key fallback load s).1
  rw [eq]
  rcases error h with wrong|missing
  · exact HayateWired.Submission.breach_failure _ m (.inl wrong)
  exact (HayateExtractor.failure _).mp missing

end
end FormalProof4FHE.HasteBoots.HayateWirePacket
