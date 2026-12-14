module
public import FormalProof4FHE.HasteBoots.WhirRowAddress

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAddressIdentity
open WhirStageReader (Spec Message Package stages planAt)
open WhirMainStages (opening bits Machine)
open WhirMainInner (Inner)
noncomputable section
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageWire (place publicLayout rowFrame masked unmasked)
open WhirSharedMachine (history)
open WhirGkrBooks (Located schema)
open WhirLiftFreeze (Source)
open WhirLookupRegistration (Setup)
open WhirJointBatch (Measured main)
open WhirJointWeights (compress)
open WhirAgreement (mix)
open WhirLiftBatch (unblind)
open WhirLiftCache (words)
open WhirMerkleCache (cache)
open WhirDeltaParent (child)
open WhirOtp (Memory)
open WhirCacheAgreement (Commitments)
open WhirLiftPhysical (tables)
open WhirJointSource (physical)
open WhirGkrTree (Identity)

open WhirStageReader (lift read Branch pre)
open WhirStageAcceptance (Pads)
variable {s : Setup} {n m g r q index : ℕ}
    {S R : Type} {step : S → OracleMachine.Command S R} {start : S}
    {pr : Digest} {u : World} {comm : Commitments}
    {c : WhirGkrLayout.Chain s n m} {data : WhirGkrTerminal.Data s}
    {cfg : Spec data.shape.extra r} {b : Branch c data cfg}
    {a aux : Memory} {fuel : ℕ}

open WhirLiftCache (Groups)
open WhirGkrBooks (Schema)
open WhirJointSource (Layout)
open WhirDeltaParent (Parent)

def Proven (b : Branch c data cfg)
    (pr : Digest) (step : S → OracleMachine.Command S R) (start : S)
    (q index : ℕ) (u : World) (comm : Commitments) (a aux : Memory) :=
  let msg := b.payload
  let pre := pre cfg msg
  let d := read cfg pr pre
  let pos := place (cfg.book.parts cfg.j) b.reg msg.values
  ∃ par first final, Located pr step start q index u comm c par first final ∧
    ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked { d with mem := a }) vals tails ∧
      Identity c data (tables c data (lift b) (physical c data (lift b) pos vals)) a aux

open WhirRowAddress (addresses Execution agreement forget)
variable {d : ℕ}

theorem prove (groups : Digest → Groups g r) (ctx : Digest) (grind : d = 17 ∨ d = 18)
    (base : WhirMainInner.Readers S R q)
    (ok : WhirMainRaw.Execution step start u ctx fuel pr grind base cfg b.payload →
      WhirAdaptiveLink.Linked b (fun par => groups par.aux) pr step start q index u comm a aux)
    (h : Execution step start u ctx fuel pr grind base cfg b.payload
      (addresses (groups (comm.roots 0)))) :
    Proven b pr step start q index u comm a aux := by
  obtain ⟨par,fst,last,loc,pass⟩ := ok (forget _ _ _ _ _ _ _ _ _ _ _ h)
  have word := agreement _ _ _ _ _ _ _ _ _ _ _ h
  rw [loc.2.1] at word
  exact ⟨par,fst,last,loc,pass word⟩

end
end FormalProof4FHE.HasteBoots.WhirAddressIdentity
