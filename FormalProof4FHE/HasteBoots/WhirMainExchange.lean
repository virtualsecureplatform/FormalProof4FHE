module
public import FormalProof4FHE.HasteBoots.WhirVeilFirst

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainExchange
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirCosetEvaluation (domain inverses)
open WhirCosetFold (fold)
open WhirSharedSumcheck (State Shift)
open WhirOodBinding (Ticket put row BlockTrace coverage pointTag)
open WhirOpeningRows (constraints)
open WhirPriorScalars (back View)
open WhirMainFold (Edge)
open WhirFoldTransfer (vertices Draws)
open WhirSharedMachine (shared history)
open WhirMultiProof (extValue)
open WhirProofRounds (Message Reply key exchange afterPoint)
open WhirProofLoop (Word indexAt indexed)
open WhirShiftBytes (evaluation indices)
open WhirForkExecution (Passed split sampled returned)
open WhirTotalView (ready view prefix_view bad)
open WhirVeilFirst (Trace expected)
open WhirCandidateLedger (Slot)
noncomputable section

variable {S R : Type} {q g b k d n : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (c : Edge S R q b k d n g) (w : World) (round : ℕ)

structure Prior (b k : ℕ) where
  word : Word b k
  alpha : Fin k → K
  last : State K

/-- Recover the prior word and state at the OOD request. Only the point,
evaluation and ordered query list are taken from the later transcript. -/
def shifts (slot : Fin c.r) (read : Input → View c.r → Prior b k)
    (i : Slot) (xs : Input) (v : View c.r) : Shift :=
  let pos := (c.plan slot).pos
  let pre := xs.take pos
  let early := back c.profile c.plan pos v
  let a := read pre early
  let dst := c.dst pre early
  let loc := indexAt b n (indices b n xs)
  ⟨d,n+1,Fin.cons (v slot) (fun j => domain (c.w^(2^k)) b (loc j)),
    Fin.cons (evaluation c.profile round pos xs)
      (fun j => fold (inverses c.w k (loc j)) k (a.word (loc j)) a.alpha),
    put a.last (row dst i)⟩

variable (fuel : ℕ) (m : Message) (pre : Input) (out : Reply)
    (word : Word b k) (alpha : Fin k → K)

def ticket : Ticket c.r b k :=
  ⟨out.queries.seed,m.nonce,word,alpha,key round m pre,
    view c.profile (key round m pre) c.plan w,out.z,extValue m.ood⟩

theorem recover (good : w ∉ bad)
    (ok : Passed w (history step q start w).2
      (exchange c.profile round fuel b n g m pre) out)
    (slot : Fin c.r) (pos : c.plan slot = ⟨pointTag,(key round m pre).length⟩)
    (read : Input → View c.r → Prior b k) (last : State K)
    (init : read (key round m pre) (view c.profile (key round m pre) c.plan w) =
      ⟨word,alpha,last⟩) (i : Slot) :
    let a := ticket c w round m pre out word alpha
    let xs := out.queries.post.input
    shifts c round slot read i xs (view c.profile xs c.plan w) =
      constraints c.w a w n d (expected c a) (put last (row (c.dst a.pre a.view) i)) := by
  have sub := WhirBlockAccess.point_prefix round fuel ok
  have clip := prefix_view c.profile _ c.plan w sub good
  have cut := (List.prefix_iff_eq_take.mp sub).symm
  have off : (c.plan slot).pos = (key round m pre).length := by rw [pos]
  obtain ⟨z,y,order⟩ := WhirShiftBytes.decoded c.profile round b n c.plan slot ok pos
    (ready _ _ _ _ good)
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨queries,hq,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  have he : queries = out.queries := congrArg Reply.queries (returned ret)
  have draw := (WhirProofRounds.drawn hq).2.2.2.1
  rw [he,WhirJointQueries.positions_eq] at draw
  rw [off] at y
  simp only [shifts,z,y,order,draw,indexed,off,cut,clip,init]
  rfl

/-- The contract on the reader is at the earlier point request.
All challenge receipts and the later shift are derived from exchange. -/
structure Run (initial last : State K) : Prop where
  accepted : Passed w (history step q start w).2
    (exchange c.profile round fuel b n g m pre) out
  covered : coverage step start q c.dst c.pick n (ticket c w round m pre out word alpha) w
  draws : Draws c.profile c.plan c.read w (history step q start w).2 k
    (vertices (inverses c.w k) word) alpha
  sums : BlockTrace step start q c.profile c.plan c.states c.msg w (c.src word)
    alpha initial last
  prior : ∃ slot read, c.plan slot = ⟨pointTag,(key round m pre).length⟩ ∧
    (∀ i, c.shifts i out.queries.post.input = shifts c round slot read i out.queries.post.input) ∧
    read (key round m pre) (view c.profile (key round m pre) c.plan w) = ⟨word,alpha,last⟩

theorem trace {initial last : State K} (good : w ∉ bad)
    (run : Run step start c w round fuel m pre out word alpha initial last) :
    ∃ (tr : Transcript) (shift : Input), pre <+: tr.input ∧ out.post = out.queries.post.input ++ shift ∧
      Trace step start c w (ticket c w round m pre out word alpha) initial last
        out.gamma tr out.queries shift (view c.profile out.queries.post.input c.plan w) := by
  obtain ⟨slot,read,pos,cfg,init⟩ := run.prior
  have eq := recover step start c w round fuel m pre out word alpha good run.accepted
    slot pos read last init
  obtain ⟨point,hp,rest⟩ := split run.accepted
  obtain ⟨queries,hq,rest⟩ := split rest
  obtain ⟨x,hx,ret⟩ := split rest
  obtain rfl := returned ret
  have first := sampled _ _ hp
  have second := sampled _ _ hx
  obtain ⟨shift,hs⟩ := (WhirGateLoop.receipt second).2
  refine ⟨afterPoint c.profile round m point.1,shift,?_,hs.symm,hq,rfl,
    ready _ _ _ _ good,⟨_,first⟩,run.covered,run.draws,run.sums,ready _ _ _ _ good,?_,?_⟩
  · have a : pre <+: key round m pre := List.prefix_append _ _
    exact a.trans ((WhirGateLoop.receipt first).2.trans (List.prefix_append _ _))
  · rw [← hs] at second
    exact second
  · intro i _ _
    rw [cfg i]
    exact eq i

end
end FormalProof4FHE.HasteBoots.WhirMainExchange
