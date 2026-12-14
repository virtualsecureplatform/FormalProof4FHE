module
public import FormalProof4FHE.HasteBoots.WhirMainObserved

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainRaw
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMainInner (Readers schedule)
open WhirMainChecks (third)
open WhirDynamicPlan (Block)
open WhirTotalView (view)
open WhirMultiProof (Cache extWord)
open WhirMainFold (Edge)
open WhirOodBinding (Node)
open WhirMainSegment (program chosen)
open WhirVeilFirst (nextNode)
open WhirProofLoop (execute advance post challenges Stage Output Record)
open WhirMainOpenings (answer Final finish)
open WhirMainStages (opening)
open WhirStageReader (Spec Message)
open WhirSharedMachine (history)
open WhirForkExecution (Passed)
open WhirProofRounds (Opening authenticate)
open WhirMerkleCache (cache)
open WhirMainConfigured (Inputs configured)
open WhirMainInitial (install)
open WhirProofRounds (key)
open WhirMainConfigured (loc0 loc1 loc2 loc3 dst2 dst3)
open WhirMainCache (inputs FirstRound readWord)
open WhirMainCarry (Matches)
open WhirMultiProof (Collision)
open WhirMainHits (Hits selfSafe)
open WhirMainCache (Shape pointAt sameState folded)
open WhirMainReconstruct (Caches build readers)
open WhirNonceLocator (Locator Correct grow)
open WhirMainRouting (select lastSelected)
open WhirMainFold (Connects)
open WhirOodBinding (Root Ends)
open WhirProofRounds (auth Queries)
open WhirMultiProof (ext_binding)
open WhirVeilFirst (expected)
open WhirOpeningRows (unique)
open WhirJointQueries (positions)
open WhirMainOpenings (attempt)
open WhirRootReader (digest digest_eq)
open WhirTotalView (bad)
noncomputable section

variable {S R : Type} {q b k d n g p r : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (w : World)
    (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)

variable {N : ℕ} (c : Edge S R q b k d n g) (round : ℕ)

def full (a : Cache) : Caches := ⟨fun _ => a,fun _ => a,fun _ => a⟩

def Round (src : Node (d+k)) (before : Input) (root : Digest)
    (dst : Node d) (after : Input) (nextRoot : Digest) (point : Input) :=
  ∃ (st : Stage k) (out : Output k) (op : Opening k),
    let word := extWord ctx round (cache step start q w) root b k
    let a := chosen c w round before st out word
    Passed w (history step q start w).2 (program c round fuel src.state before st) out ∧
    Passed w (history step q start w).2
      (authenticate ctx root round b out.reply.queries.unique op) () ∧
    dst = nextNode c w a (advance k st.checks out.trace src.state)
      (answer c.w a.alpha op out.reply.queries) out.reply.gamma ∧
    after = out.reply.post ∧ nextRoot = st.msg.nextRoot ∧
    point = key round st.msg (WhirProofLoop.after before out)

def FinalRound (src : Node 9) (before : Input) (root : Digest) :=
  let c := (schedule pr grind base).last
  ∃ (polys : Fin 3 → WhirPublicRounds.Poly)
    (recs : Record 3) (proof : Final),
    let tr : Transcript := ⟨post 3 recs before,pr⟩
    let e := advance 3 polys recs src.state
    Passed w (history step q start w).2 (execute pr 3 fuel 3 polys 0 before src.state.sigma) recs ∧
    Passed w (history step q start w).2
      (finish tr proof ctx root g c.w (challenges recs) e.weight e.sigma) ()

def Execution :=
  let maps := full (cache step start q w)
  let a := build step ctx pr grind base spec maps
  let cfg := readers step ctx pr grind base spec maps
  ∃ x y z u v h rx ry rz px py pz,
    FirstRound step start w ctx fuel pr grind base spec msg a x u rx px ∧
    Round step start w ctx fuel (schedule pr grind cfg).second 1
      x u rx y v ry py ∧
    Round step start w ctx fuel (third pr grind cfg) 2
      y v ry z h rz pz ∧
    FinalRound step start w ctx fuel pr grind base z h rz

theorem complete (ok : Execution step start w ctx fuel pr grind base spec msg) :
    WhirMainObserved.Execution step start w ctx fuel pr grind base spec msg
      (full (cache step start q w)) := by
  obtain ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,one,two,three,four⟩ := ok
  obtain ⟨s,t,o,checks⟩ := two
  obtain ⟨s',t',o',checks'⟩ := three
  obtain ⟨polys,recs,proof,endOk⟩ := four
  exact ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,one,
    ⟨s,t,o,fun _ _ => rfl,checks⟩,⟨s',t',o',fun _ _ => rfl,checks'⟩,
    polys,recs,proof,fun _ _ => rfl,endOk⟩

end
end FormalProof4FHE.HasteBoots.WhirMainRaw
