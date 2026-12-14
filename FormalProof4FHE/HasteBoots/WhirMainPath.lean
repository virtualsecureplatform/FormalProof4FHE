module
public import FormalProof4FHE.HasteBoots.WhirMainTickets
public import FormalProof4FHE.HasteBoots.WhirMainChecks
public import FormalProof4FHE.HasteBoots.WhirMainSegment

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainPath
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history)
open WhirForkExecution (Passed)
open WhirMultiProof (extWord Cache Collision Quartic)
open WhirProofLoop (execute advance challenges post Record Stage Output)
open WhirProofRounds (Opening authenticate)
open WhirMainSegment (chosen trace)
open WhirVeilFirst (nextNode)
open WhirMainOpenings (answer attempt Final finish)
open WhirMainInner (Readers schedule corrected initial node)
open WhirOodBinding (Node Ends)
open WhirFoldTransfer (layout covered)
open WhirMainFold (Edge Connects Chain)
open WhirMainChecks (third batch)
open WhirTotalView (bad view ready)
open WhirAuthenticatedChain (Slot All snapshot)
open WhirStageReader (Message Spec read pre)
open WhirMainStages (opening)
open WhirMainColumns (combined Columns mask)
open WhirLiftCache (Groups words)
open WhirMerkleCache (cache)
open WhirVeilWire (Proof response)
noncomputable section

variable {S R : Type} {q b k d n g p r : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (w : World)
    (slots : Fin 6 → Slot S R) (ctx : Digest) (fuel : ℕ)
    (c : Edge S R q b k d n g) (round : ℕ)

/-- A middle round opens the preceding root and sends the new transcript
and new root to the next one. -/
def Later (src : Node (d+k)) (before : Input) (root : Digest)
    (dst : Node d) (after : Input) (nextRoot : Digest) :=
  ∃ (old : Cache) (i : Fin 6) (st : Stage k) (out : Output k) (op : Opening k),
    let word := extWord ctx round old root b k
    let a := chosen c w round before st out word
    snapshot step start q (slots i) w = ⟨ctx,root,old,b⟩ ∧
    src.root = c.src word ∧
    WhirMainTickets.Selected step start round w fuel c src.state before st out word ∧
    Passed w (history step q start w).2
      (authenticate ctx root round b out.reply.queries.unique op) () ∧
    dst = nextNode c w a (advance k st.checks out.trace src.state)
      (answer c.w a.alpha op out.reply.queries) out.reply.gamma ∧
    after = out.reply.post ∧ nextRoot = st.msg.nextRoot

theorem connects {src : Node (d+k)} {before after : Input} {root nextRoot : Digest} {dst : Node d}
    (good : w ∉ bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32) (all : All step start q slots w)
    (size : src.state.size = 2^(d+k)) (cap : n ≤ 106) (counts : WhirMainTickets.Counts n)
    (run : Later step start w slots ctx fuel c round src before root dst after nextRoot) :
    Connects step start q c w src dst ∧ dst.state.size = 2^d := by
  obtain ⟨old,i,st,out,op,mark,link,ok,auth,eq,_,_⟩ := run
  let word := extWord ctx round old root b k
  obtain ⟨tr,shift,_,_,h⟩ := trace step start c w round fuel src.state before st out word good size
    (WhirMainTickets.valid step start round w fuel c _ _ _ _ _ good timely counts ok)
  have safe := WhirMainOpenings.safe step start w slots all mark auth
  have conn := WhirMainOpenings.middle step start w c (chosen c w round before st out word)
    h op (ctx := ctx) (round := round) rfl safe auth cap
  rw [eq]
  change Connects step start q c w ⟨c.src word,src.state⟩ _ at conn
  rw [← link] at conn
  exact ⟨conn,h.sums.1⟩

variable (pr : Digest) (grind : g = 17 ∨ g = 18) (cfg : Readers S R q)
    (spec : Spec p r) (msg : Message spec)

def Last (src : Node 9) (before : Input) (root : Digest) :=
  let c := (schedule pr grind cfg).last
  ∃ (old : Cache) (i : Fin 6) (polys : Fin 3 → WhirPublicRounds.Poly)
    (recs : Record 3) (proof : Final),
    let word := extWord ctx 3 old root 12 3
    let tr : Transcript := ⟨post 3 recs before,pr⟩
    let e := advance 3 polys recs src.state
    snapshot step start q (slots i) w = ⟨ctx,root,old,12⟩ ∧
    src.root = c.src word ∧
    Passed w (history step q start w).2 (execute pr 3 fuel 3 polys 0 before src.state.sigma) recs ∧
    (∃ a : WhirBlockAccess.Layout 3 c, ∃ reader,
      WhirDynamicAccess.Local 3 w c reader src.state before word a ∧
      WhirMainTickets.LastSelection step before c a cfg.pick) ∧
    Passed w (history step q start w).2
      (finish tr proof ctx root g c.w (challenges recs) e.weight e.sigma) ()

theorem ends {src : Node 9} {before : Input} {root : Digest}
    (good : w ∉ bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32) (all : All step start q slots w) (size : src.state.size = 2^9)
    (run : Last step start w slots ctx fuel pr grind cfg src before root) :
    Ends step start q cfg.pick (schedule pr grind cfg).last w src := by
  obtain ⟨old,i,polys,recs,proof,mark,link,loop,⟨a,reader,localOk,pick⟩,ok⟩ := run
  let c := (schedule pr grind cfg).last
  let word := extWord ctx 3 old root 12 3
  let tr : Transcript := ⟨post 3 recs before,pr⟩
  have cover := WhirMainTickets.terminal step start w fuel src.state before c a cfg.pick good
    localOk.1 localOk.2.2.2.2.1 loop pick ok timely
  have inputs := WhirDynamicAccess.inputs 3 w c reader src.state before word good loop a localOk
  have block := WhirProofLoop.block_ok 3 fuel c w (history step q start w).2 loop inputs
  obtain ⟨sums,draws,_⟩ := WhirPublicRounds.block_ok c w 3 step start word
    (challenges recs) src.state _ size block
  have safe := WhirMainOpenings.final_safe step start w slots all mark ok
  exact WhirMainOpenings.last step start w c cfg.pick src _ tr proof ctx root old
    (challenges recs) safe link sums draws cover ok

def First (dst : Node 17) (after : Input) (root : Digest) :=
  let c := (schedule pr grind cfg).first
  let v := opening spec msg pr
  let word := fun i j => corrected v (layout 19 1 (i,j))
  let before := msg.out.second.1
  let reader := read spec pr (pre spec msg)
  ∃ (st : Stage 1) (out : Output 1) (otp : Quartic) (tail : Fin 228 → Quartic)
    (num : ℕ) (groups : Groups num r) (cols : Columns groups) (tree : Digest)
    (y : Proof out.reply.queries.post.input) (quot : Fin 227 → Quartic) (z : K),
    let key := out.reply.queries.post.input
    let a := chosen c w 0 before st out word
    msg.suffix = WhirVeilOffsets.suffix otp tail ∧
    WhirMainTickets.Selected step start 0 w fuel c (initial v) before st out word ∧
    reader.word = words groups 19 1 (cache step start q w) ∧
    reader.init.1 = mask (cache step start q w) ctx tree ∧
    Passed w (history step q start w).2
      (batch pr fuel groups cols ctx tree key out.reply.post v.tail y quot) (after,z) ∧
    dst = nextNode c w a (advance 1 st.checks out.trace (initial v))
      (response key (combined groups cols key msg.out.fold.xs) y c.w a.alpha) out.reply.gamma ∧
    root = st.msg.nextRoot

theorem beginRound {dst : Node 17} {after : Input} {root : Digest}
    (good : w ∉ bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32) (safe : ¬ Collision (cache step start q w))
    (sound : WhirVeilOffsets.Sound pr spec step start q w)
    (draws : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (run : First step start w ctx fuel pr grind cfg spec msg dst after root) :
    Connects step start q (schedule pr grind cfg).first w
      (node pr grind cfg (opening spec msg pr)) dst ∧ dst.state.size = 2^17 := by
  obtain ⟨st,out,otp,tail,num,groups,cols,tree,y,quot,z,bytes,valid,rows,init,check,eq,_⟩ := run
  let c := (schedule pr grind cfg).first
  let v := opening spec msg pr
  let word := fun i j => corrected v (layout 19 1 (i,j))
  let key := out.reply.queries.post.input
  obtain ⟨tr,shift,sub,postEq,h⟩ := trace step start c w 0 fuel (initial v) msg.out.second.1
    st out word good rfl (WhirMainTickets.valid step start 0 w fuel c _ _ _ _ _ good timely (Or.inl rfl) valid)
  obtain ⟨opened,done,test⟩ := WhirMainChecks.accepted step start w pr fuel groups cols
    ctx tree key out.reply.post v.tail y quot check
  rw [postEq] at done
  have auth := WhirMainColumns.authenticated groups cols _ ctx tree key pr spec msg safe opened rows init
  rw [eq]
  refine ⟨?_,h.sums.1⟩
  exact WhirVeilOffsets.first pr spec msg step start q grind cfg sound draws bytes
    (chosen c w 0 msg.out.second.1 st out word) rfl h after
    (combined groups cols key msg.out.fold.xs) y quot z auth sub done test

/-- Each successive sumcheck starts at the preceding transcript and
opens precisely the preceding root. The last polynomial has no OOD round. -/
def Path :=
  ∃ x y z a b' c' rx ry rz,
    First step start w ctx fuel pr grind cfg spec msg x a rx ∧
    Later step start w slots ctx fuel (schedule pr grind cfg).second 1 x a rx y b' ry ∧
    Later step start w slots ctx fuel (third pr grind cfg) 2 y b' ry z c' rz ∧
    Last step start w slots ctx fuel pr grind cfg z c' rz

theorem chain (good : w ∉ bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32) (all : All step start q slots w)
    (safe : ¬ Collision (cache step start q w))
    (sound : WhirVeilOffsets.Sound pr spec step start q w)
    (draws : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (path : Path step start w slots ctx fuel pr grind cfg spec msg) :
    Chain step start q (schedule pr grind cfg) w (node pr grind cfg (opening spec msg pr)) := by
  obtain ⟨x,y,z,a,b',c',rx,ry,rz,one,two,three,four⟩ := path
  obtain ⟨hx,sx⟩ := beginRound step start w ctx fuel pr grind cfg spec msg good timely safe sound draws one
  obtain ⟨hy,sy⟩ := connects step start w slots ctx fuel (schedule pr grind cfg).second 1
    good timely all sx (by decide) (Or.inl rfl) two
  obtain ⟨hz,sz⟩ := connects step start w slots ctx fuel (third pr grind cfg) 2
    good timely all sy (by decide) (Or.inr (Or.inl rfl)) three
  exact ⟨x,y,z,hx,hy,(WhirMainChecks.third_eq step start w pr grind cfg y z).mp hz,
    ends step start w slots ctx fuel pr grind cfg good timely all sz four⟩

end
end FormalProof4FHE.HasteBoots.WhirMainPath
