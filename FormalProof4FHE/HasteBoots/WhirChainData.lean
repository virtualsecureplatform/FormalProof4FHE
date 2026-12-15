module
public import FormalProof4FHE.HasteBoots.WhirChainReplay
public import FormalProof4FHE.HasteBoots.WhirInputJoint
public import FormalProof4FHE.HasteBoots.WhirGuardedWitness

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirChainData
noncomputable section
open InputIndexedOracle NativeTranscript ObservationReplay
open NativeRootMessage (Digest)
open WhirChainReplay (Slots At)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open WhirRepresentative (step empty)
open WhirSharedMachine (shared history)
open WhirMerkleCache (past cache)
open WhirLookupRegistration (Setup Prelude)
open WhirLiftTerminal (Stage jobs)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirMultiplicity (publicData)
open WhirConcreteDomain (geometry)
open WhirCausalVerifier (RoundReport program)
open WhirForkExecution (Passed Check)
open WhirPreludeTrace (pass)
open WhirContinuation (Trace)
open OracleProgram (run)

abbrev Data := Trace × Slots
variable {br ks : Setup} {n m k index : ℕ} [NeZero k]
    (pow18 : Bool) (d : Digest) (q fuel : ℕ)
    (st : Parent → Stage br ks n m k) (ctx : Digest)
    (prog : Check (WhirForkVerifier.Result k)) (w : World)
    (a : Parent) (p : Wire k) (o : Output k)

def certifies (data : Data) :=
  let pub := publicData ctx (registered (design (jobs st)))
  let z := geometry pow18
  let c := cache (step k) prog q w
  (run (WhirRepresentative.run d pub q fuel (empty z) a p o) (shared w)).run.1 = some data.1 ∧
    At d pub z q w c a p o data.1 data.2

theorem exists_iff :
    (∃ data, certifies pow18 d q fuel st ctx prog w a p o data) ↔
      RoundReport pow18 d q fuel st ctx prog w a p o := by
  constructor
  · rintro ⟨⟨r,js⟩,hit,h⟩
    exact ⟨r,hit,(WhirChainReplay.exists_iff _ _ _ _).mp ⟨js,h⟩⟩
  · rintro ⟨r,hit,h⟩
    obtain ⟨js,ok⟩ := (WhirChainReplay.exists_iff _ _ _ _).mpr h
    exact ⟨(r,js),hit,ok⟩

variable (attempts : ℕ) (mode : Prelude br ks index k)

set_option maxHeartbeats 1000000 in
theorem stable {v : World} {data : Data}
    (hit : (history (step k) q (program pow18 d q fuel attempts mode st ctx) w).1 =
      .inr (some (a,p,o)))
    (same : (past (step k) (program pow18 d q fuel attempts mode st ctx) q w).run =
      (past (step k) (program pow18 d q fuel attempts mode st ctx) q v).run)
    (ok : certifies pow18 d q fuel st ctx (program pow18 d q fuel attempts mode st ctx) w a p o data) :
    certifies pow18 d q fuel st ctx (program pow18 d q fuel attempts mode st ctx) v a p o data := by
  let pub := publicData ctx (registered (design (jobs st)))
  let boot := WhirMultiplicity.prepare (registered (design (jobs st)))
    (WhirLookupRegistration.before d fuel attempts br ks mode)
  let start := program pow18 d q fuel attempts mode st ctx
  have reached : WhirRepresentative.Reached (geometry pow18) d pub q fuel boot w a p o data.1 :=
    ⟨hit,ok.1⟩
  have tail := (WhirCausalTrace.parts d pub (geometry pow18) q fuel boot reached).2
  obtain ⟨hist,mem⟩ := WhirMerkleCache.stable (step k) start (le_refl q) v w same
  have agree : Agrees (shared v) (history (step k) q start w).2 := by
    rw [hist]
    exact (OracleProgram.run_replay _).truthful _
  refine ⟨(pass tail agree).1,?_⟩
  rw [← mem]
  exact WhirChainReplay.replay d pub (geometry pow18) q fuel tail agree ok.2

end
end FormalProof4FHE.HasteBoots.WhirChainData
