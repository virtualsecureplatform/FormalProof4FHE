module
public import FormalProof4FHE.HasteBoots.WhirLinkedAudit
public import FormalProof4FHE.HasteBoots.WhirAdaptiveStage
public import FormalProof4FHE.HasteBoots.WhirUniqueScalar

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveLink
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

open WhirGkrExecution (execute draws Wires muTag)
open WhirForkExecution (scalar Passed)
open WhirUniqueScalar (Unique)

open WhirRootRegistration (Entry entry source)
open WhirMuAnchor (Anchor extendsChild)
open WhirMainStages (opening)
open WhirMainInner (Inner)

def Linked (b : Branch c data cfg) (groups : Parent → Groups g r)
    (pr : Digest) (step : S → OracleMachine.Command S R) (start : S)
    (q index : ℕ) (u : World) (comm : Commitments) (a aux : Memory) :=
  let msg := b.payload
  let pre := pre cfg msg
  let d := read cfg pr pre
  let pos := place (cfg.book.parts cfg.j) b.reg msg.values
  ∃ par first final, Located pr step start q index u comm c par first final ∧
    (d.word = words (groups par) 19 1 (cache step start q u) →
    ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked { d with mem := a }) vals tails ∧
      Identity c data (tables c data (lift b) (physical c data (lift b) pos vals)) a aux)


theorem link {book : Digest → Entry s r} {groups : Parent → Groups g r}
    (unique : Unique step start q pr muTag u)
    (anchor : Anchor pr fuel u (history step q start u).2 c.mu b.payload.head)
    (matchRoot : book (comm.roots 0) = entry b)
    (draws : WhirStageAudit.Draws pr fuel cfg b.payload u (history step q start u).2)
    (h : WhirAdaptiveStage.Recovered b (source book groups) pr step start q index u comm a aux)
    (inner : Inner (opening cfg b.payload pr)) :
    Linked b groups pr step start q index u comm a aux := by
  obtain ⟨par,fst,last,loc,ok⟩ := h
  rw [loc.2.1] at matchRoot
  exact ⟨par,fst,last,loc,fun word =>
    ok (congrArg Entry.desc matchRoot) (congrArg Entry.layout matchRoot)
      ((extendsChild unique loc anchor).trans (List.prefix_append _ _))
      ⟨fuel,draws.1⟩ draws.2.1 draws.2.2 word inner⟩

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveLink
