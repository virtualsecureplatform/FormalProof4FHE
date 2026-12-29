module
public import FormalProof4FHE.HasteBoots.HayateParameterSizes
public import FormalProof4FHE.HasteBoots.HayateProfileResult

@[expose] public section
/-!
# Prepending the eight parameter calls to a command verifier

The second phase receives the computed digests and its original
state. Its clock starts at zero. Setup comparison uses only the
recorded replies and the supplied key roots. Every claim here is
for the same unrestricted world as the rest of verification.
-/
namespace FormalProof4FHE.HasteBoots.HayateSetupDriver

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open HayateProfileBytes (app)
open HayateOracleSetup (Answers Keys decode compute)
open HayateParameterBytes (inputs)
open HayatePrefetch (Store)
open HayateCommands (Mode Driver verifier)
open HayateCommandRun (begin)
open HayateDriverMap (mode)
open HayateProfileResult (trusted)
open HayateReference (finish)
open HayateXofReader (run)
open HayateDigestLog (asked)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 21500

variable {S Z : Type} (prof : Protocol16BlowupProfile) (d : Answers → Driver S)

def continueWith (ds : List Digest) : Driver S :=
  match decode ds with
  | some a => d a
  | none => fun _ _ _ => .reject

def driver := HayatePrefetch.driver (inputs prof) (continueWith d)

def wire (roots : Keys) (z : Store S) : Input :=
  match decode z.1 with
  | some a => a.public roots
  | none => []

def load (z : Digest × S) : Digest × Store S := (z.1,[],z.2)

def init (f : Z → Digest × S) : Z → Digest × Store S := load ∘ f

variable (m : ℕ) (w : World) (z : Digest × S) (steps : ℕ)
    (limit : 1830 ≤ m)

def actual :=
  HayateArchive.result (verifier m (driver prof d)) w (begin app (load z)) (8+steps)

include limit

theorem calls (x : Input) (mem : x ∈ inputs prof) :
    asked (verifier m (driver prof d)) w (begin app (load z)) (8+steps)
      x (HayateOracleSetup.hash w x) :=
  HayatePrefetch.receipt (inputs prof) (continueWith d) m w (HayateFlow.start app z.1)
    z.2 (HayateParameterSizes.fits prof limit) steps x mem

theorem run_eq :
    let ds := (inputs prof).map (HayateOracleSetup.hash w)
    (actual prof d m w z steps).1 =
      (run (verifier m (d (compute w prof))) w (begin app z) steps).map (mode (Prod.mk ds)) := by
  have h := HayatePrefetch.full (inputs prof) (continueWith d) m w (HayateFlow.start app z.1)
    z.2 (HayateParameterSizes.fits prof limit) steps
  simp only [continueWith,HayateOracleSetup.decoded] at h
  unfold actual
  rw [HayateArchive.value]
  exact h

theorem request_eq :
    (verifier m (driver prof d)).ask (8+steps) (actual prof d m w z steps).1 =
      (verifier m (d (compute w prof))).ask steps
        (run (verifier m (d (compute w prof))) w (begin app z) steps) := by
  have h := HayatePrefetch.requests (inputs prof) (continueWith d) m w (HayateFlow.start app z.1)
    z.2 (HayateParameterSizes.fits prof limit) steps
  simp only [continueWith,HayateOracleSetup.decoded] at h
  unfold actual
  rw [HayateArchive.value]
  exact h

theorem supplied (roots : Keys) (verify : Store S → Prop)
    (pass : finish verify (actual prof d m w z steps).1) :
    trusted (wire roots) (actual prof d m w z steps).1 = (compute w prof).public roots := by
  rw [run_eq prof d m w z steps limit] at pass ⊢
  generalize run (verifier m (d (compute w prof))) w (begin app z) steps = last at pass ⊢
  rcases last with _|(_|_)
  · exact False.elim pass
  · simp only [Option.map_some,mode,trusted,wire,HayateOracleSetup.decoded]
  exact False.elim pass

theorem accepts (verify : S → Prop) :
    finish (fun data => verify data.2) (actual prof d m w z steps).1 ↔
      finish verify (run (verifier m (d (compute w prof))) w (begin app z) steps) := by
  rw [run_eq prof d m w z steps limit]
  rcases run (verifier m (d (compute w prof))) w (begin app z) steps with _|(_|_) <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateSetupDriver
