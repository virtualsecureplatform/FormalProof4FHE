module
public import FormalProof4FHE.HasteBoots.WhirUniqueScalar

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMuAnchor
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

open WhirStageReader (lift read Branch Recovered pre)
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

def Anchor (pr : Digest) (fuel : ℕ) (w : World) (log : List Observation)
    (mu : WhirGoldFour.K) (head : Input) :=
  ∃ xs ys, xs <+: head ∧ Passed w log (scalar pr fuel muTag xs) (ys,mu)

/-- A stage appended to a successful GKR execution automatically
carries the required challenge receipt. -/
theorem appended {wire : Wires s} {pre mid : Input} {log : List Observation}
    (run : Passed u log (execute pr fuel wire pre) (mid,draws c)) (suffix : Input) :
    Anchor pr fuel u log c.mu (mid ++ suffix) := by
  have sub := (WhirGkrExecution.executed pr fuel wire run).1
  obtain ⟨x,h,ok⟩ := WhirForkExecution.split run
  obtain ⟨_,_,ok⟩ := WhirForkExecution.split ok
  obtain ⟨_,_,ret⟩ := WhirForkExecution.split ok
  have eq : x.2 = c.mu := congrArg (fun a => a.2.mu) (WhirForkExecution.returned ret)
  exact ⟨pre,x.1,sub.trans (List.prefix_append _ _),eq ▸ h⟩

theorem extendsChild {par : Parent} {fst last head : Input}
    (unique : Unique step start q pr muTag u)
    (loc : Located pr step start q index u comm c par fst last)
    (anchor : Anchor pr fuel u (history step q start u).2 c.mu head) :
    (child pr par u).input <+: head := by
  obtain ⟨f,_,tables⟩ := loc.2.2.2.tables
  obtain ⟨xs,ys,pre,_,_,done⟩ := loc.2.2.2.time.first
  obtain ⟨x,y,sub,hit⟩ := anchor
  have eq : xs = x := unique xs ys x y c.mu done (WhirForkExecution.sampled pr fuel hit)
  subst x
  exact (WhirLookupRetry.decoded pr f tables).1.trans
    ((List.prefix_append _ _).trans (pre.trans sub))

def Linked (b : Branch c data cfg) (groups : Parent → Groups g r)
    (pr : Digest) (step : S → OracleMachine.Command S R) (start : S)
    (q index : ℕ) (u : World) (comm : Commitments) (a aux : Memory) :=
  let msg := b.payload
  let pre := pre cfg msg
  let d := read cfg pr pre
  let pos := place (cfg.book.parts cfg.j) b.reg msg.values
  ∃ par first final, Located pr step start q index u comm c par first final ∧
    (Pads d a → d.word = words (groups par) 19 1 (cache step start q u) →
    ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked d) vals tails ∧
      Identity c data (tables c data (lift b) (physical c data (lift b) pos vals)) a aux)

theorem link {groups : Parent → Groups g r}
    (unique : Unique step start q pr muTag u)
    (anchor : Anchor pr fuel u (history step q start u).2 c.mu b.payload.head)
    (h : WhirRootRegistration.Resolved b groups pr step start q index u comm a aux) :
    Linked b groups pr step start q index u comm a aux := by
  obtain ⟨par,fst,last,loc,ok⟩ := h
  exact ⟨par,fst,last,loc,ok ((extendsChild unique loc anchor).trans (List.prefix_append _ _))⟩

end
end FormalProof4FHE.HasteBoots.WhirMuAnchor
