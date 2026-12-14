module
public import FormalProof4FHE.HasteBoots.WhirAdaptiveAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRowAddress
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirMainInner (Readers schedule corrected initial)
open WhirMainChecks (third batch)
open WhirDynamicPlan (Block)
open WhirTotalView (view)
open WhirMultiProof (Cache extWord Quartic)
open WhirMainFold (Edge)
open WhirOodBinding (Node Root)
open WhirMainSegment (program chosen)
open WhirMainPath (Later First Last Path)
open WhirVeilFirst (nextNode)
open WhirProofLoop (execute advance post challenges Stage Output Record)
open WhirMainOpenings (answer Final finish)
open WhirMainColumns (Columns combined mask)
open WhirLiftCache (Groups words)
open WhirMainStages (opening)
open WhirStageReader (Spec Message read pre)
open WhirSharedMachine (history)
open WhirAuthenticatedChain (Slot snapshot)
open WhirForkExecution (Passed)
open WhirProofRounds (Opening authenticate)
open WhirFoldTransfer (layout)
open WhirMerkleCache (cache)
open WhirVeilWire (Proof response)
open WhirRootReader (digest digest_eq)
open WhirAuthenticatedChain (All)
open WhirMainConfigured (Inputs configured)
open WhirMainInitial (install)
open WhirMultiProof (Safe targets)
open WhirMerkleCache (cut cache_eq prefix_seen)
open WhirDigestReads (On)
open WhirProofLoop (after)
open WhirProofRounds (key)
noncomputable section

variable {S R : Type} {q b k d n g p r : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (w : World)
    (slots : Fin 6 → Slot S R) (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)
    (a : Inputs)


open WhirLiftCache (Group blockAt)
open WhirMainCache (inputs)
open WhirMainReconstruct (build readers)
open WhirMainRaw (Round FinalRound full)

abbrev Address := Σ a : Group, Fin a.rows

def addresses (G : Groups n r) (i : Fin r) : Address :=
  ⟨G.group (G.row i).1,(G.row i).2⟩

theorem same {m : ℕ} {G : Groups n r} {H : Groups m r} (eq : addresses G = addresses H)
    (old : Cache) :
    words G b k old = words H b k old := by
  funext i j
  let get := fun a : Address =>
    let loc := (layout b k).symm j
    WhirPulled.lift (WhirMultiProof.baseValue (blockAt a.1 b k old loc.1 a.2 loc.2))
  exact congrArg get (congrFun eq i)

variable (addr : Fin r → Address)

/-- Keep the physical row identifiers from the very same first-round witness. -/
def First (dst : Node 17) (after : Input) (root : Digest) (point : Input) :=
  let c := (schedule pr grind (configured step ctx pr grind base spec (install pr spec (inputs ctx pr spec a)))).first
  let v := opening spec msg pr
  let word := fun i j => corrected v (layout 19 1 (i,j))
  let before := msg.out.second.1
  let reader := read spec pr (pre spec msg)
  ∃ (st : Stage 1) (out : Output 1) (otp : Quartic) (tail : Fin 228 → Quartic)
    (num : ℕ) (groups : Groups num r) (cols : Columns groups) (tree : Digest)
    (y : Proof out.reply.queries.post.input) (quot : Fin 227 → Quartic) (z : K),
    let key := out.reply.queries.post.input
    let ticket := chosen c w 0 before st out word
    addresses groups = addr ∧
    msg.suffix = WhirVeilOffsets.suffix otp tail ∧
    msg.rhs = WhirMultiProof.extValue otp ∧
    Passed w (history step q start w).2 (program c 0 fuel (initial v) before st) out ∧
    reader.word = words groups 19 1 (cache step start q w) ∧
    reader.init.1 = mask (cache step start q w) ctx tree ∧
    Passed w (history step q start w).2
      (batch pr fuel groups cols ctx tree key out.reply.post v.tail y quot) (after,z) ∧
    dst = nextNode c w ticket (advance 1 st.checks out.trace (initial v))
      (response key (combined groups cols key msg.out.fold.xs) y c.w ticket.alpha) out.reply.gamma ∧
    root = st.msg.nextRoot ∧ point = WhirProofRounds.key 0 st.msg (WhirProofLoop.after before out)

def Execution :=
  let maps := full (cache step start q w)
  let a := build step ctx pr grind base spec maps
  let cfg := readers step ctx pr grind base spec maps
  ∃ x y z u v h rx ry rz px py pz,
    First step start w ctx fuel pr grind base spec msg a addr x u rx px ∧
    Round step start w ctx fuel (schedule pr grind cfg).second 1
      x u rx y v ry py ∧
    Round step start w ctx fuel (third pr grind cfg) 2
      y v ry z h rz pz ∧
    FinalRound step start w ctx fuel pr grind base z h rz


theorem forget (h : Execution step start w ctx fuel pr grind base spec msg addr) :
    WhirMainRaw.Execution step start w ctx fuel pr grind base spec msg := by
  obtain ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,one,rest⟩ := h
  obtain ⟨s,o,otp,tail,n,G,cols,tree,y',quot,z',_,passed⟩ := one
  exact ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,⟨s,o,otp,tail,n,G,cols,tree,y',quot,z',passed⟩,rest⟩

theorem exact_range :
    WhirMainRaw.Execution step start w ctx fuel pr grind base spec msg ↔
      ∃ addr, Execution step start w ctx fuel pr grind base spec msg addr := by
  constructor
  · rintro ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,one,rest⟩
    obtain ⟨s,o,otp,tail,n,G,cols,tree,y',quot,z',passed⟩ := one
    exact ⟨addresses G,x,y,z,u,v,h,rx,ry,rz,px,py,pz,
      ⟨s,o,otp,tail,n,G,cols,tree,y',quot,z',rfl,passed⟩,rest⟩
  · rintro ⟨addr,h⟩
    exact forget _ _ _ _ _ _ _ _ _ _ _ h

theorem agreement (G : Groups n r)
    (h : Execution step start w ctx fuel pr grind base spec msg (addresses G)) :
    (read spec pr (pre spec msg)).word = words G 19 1 (cache step start q w) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,one,_⟩ := h
  obtain ⟨_,_,_,_,_,H,_,_,_,_,_,eq,_,_,_,word,_⟩ := one
  exact word.trans (same eq _)

end
end FormalProof4FHE.HasteBoots.WhirRowAddress
