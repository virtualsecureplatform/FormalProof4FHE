module
public import FormalProof4FHE.HasteBoots.WhirNonceSchedule
public import FormalProof4FHE.HasteBoots.WhirAnswerCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicAccess
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history shared)
open WhirForkExecution (Check Passed next split returned)
open WhirProofProgram (Base prepare base)
open WhirProofRounds (Final Opening authenticate finish attempt)
open WhirProofLoop (Proof Record Stage Output Prefix Inputs advance execute roundProgram
  startResponse responseAt challenges post shift node saved)
open WhirOodBinding (Auxiliary Node)
open WhirSharedPath (Instance initialState sourceWord)
open WhirBatchBridge (Data)
open WhirInstanceFrame (weights)
open WhirMultiProof (Cache extWord)
open WhirPriorScalars (View)
open WhirAuthenticatedChain (Slot snapshot)
open WhirFinalWeights (rebuild)
open WhirFoldTransfer (covered)
open WhirPublicRounds (Poly)
open WhirSharedSumcheck (State)

open WhirContinuation (Trace one two three endInput Reads check)
open WhirBlockAccess (pointView Boundary Start phase)
open WhirPriorScalars (Ready)
open WhirMerkleCache (cache)


open WhirTotalView (view ready bad prefix_view)
open WhirBlockAccess (Layout read)
open WhirOodBinding (Config Edge Root coverage)
open WhirPublicRounds (states shifts message)
open WhirSharedSumcheck (Shift)
open WhirProofLoop (Word chosen after)
open WhirBoundaryMachine (Boundaries)
open WhirPriorScalars (back)
open MeasureTheory

open WhirViewMachine (ticketView queryView Seed Jump)
open WhirOodBinding (pointTag)
open WhirProofLoop (indexAt)
open WhirFoldAnswers (answers folded)
open WhirShiftMachine (build)

noncomputable section
variable {S R : Type} {q g b k d t : ℕ} (round : ℕ)
    (u : World)


open WhirPublicRounds (Replay)
open WhirBlockAccess (unique)
open WhirAlphaPlan (plan earlier)

variable (cfg : Config b k d t g)
    (actual : Input → View cfg.r → Replay b (d+k))
    (s : State K) (pre : Input) (word : Word b k)

def Local (a : Layout round cfg) :=
  a.offset = pre.length ∧
  cfg.states = states cfg actual ∧ cfg.msg = message ∧
  cfg.read = (fun key w => (actual key w).pending) ∧
  a.init pre (view cfg.profile pre cfg.plan u) = (word,s) ∧
  ∀ key : Input, pre <+: key → ∀ v, actual key v = read round cfg a key v

theorem inputs {fuel : ℕ} {log : List Observation} {msg : Fin k → Poly} {out : Record k}
    (good : u ∉ bad)
    (ok : Passed u log (execute cfg.profile round fuel k msg 0 pre s.sigma) out)
    (a : Layout round cfg) (h : Local round u cfg actual s pre word a) :
    Inputs round cfg u word msg out pre s := by
  obtain ⟨len,hs,hm,hr,init,agree⟩ := h
  refine ⟨actual,hs,hm,hr,?_⟩
  apply WhirAlphaReader.replay round cfg fuel _ _ _ _ _ _ _ _ ok
  intro key lower upper
  let w := view cfg.profile key cfg.plan u
  have hit : Ready cfg.profile key cfg.plan u w := ready _ _ _ _ good
  have proj : Ready cfg.profile key (plan cfg.profile round k 0 pre.length) u
      (fun i => w (a.idx i)) := by
    intro i
    rw [← len,← a.slots i]
    exact hit _
  have alpha := unique proj (earlier cfg.profile round fuel ok upper)
  refine ⟨w,hit,?_⟩
  rw [agree key lower w]
  unfold WhirBlockAccess.read
  have small : back cfg.profile cfg.plan pre.length w = view cfg.profile pre cfg.plan u :=
    prefix_view _ _ _ _ lower good
  rw [len,← List.prefix_iff_eq_take.mp lower,small,init,alpha]
  rfl

variable (step : S → OracleMachine.Command S R) (start : S)
    (edge : Edge S R q b k d t g)
    (scan : Input → View edge.r → Replay b (d+k))
    (reader : Input → View edge.r → Root d × Shift)
    (stage : Stage k) (output : Output k) (response : Fin (2^b) → K)

theorem phase {fuel : ℕ} (good : u ∉ bad)
    {opening : List ℕ → Check Unit} {log : List Observation}
    (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) output)
    (a : Layout round edge.toConfig) (slot : Fin edge.r)
    (h : Local round u edge.toConfig scan s pre word a)
    (pos : edge.plan slot = ⟨pointTag,(WhirProofRounds.key round stage.msg (after pre output)).length⟩)
    (hs : edge.shifts = shifts edge reader)
    (wired : ∀ key : Input, pre <+: key → ∀ v,
      reader key v = build round edge a slot (answers round edge a) key v)
    (cover : coverage step start q edge.dst edge.pick t
      (chosen round q edge pre stage output word (ticketView round u edge pre stage output)) u)
    (auth : ∀ i, let loc := indexAt b t output.reply.queries.ordered i
      folded edge.w word (challenges output.trace) loc = response loc) :
    Prefix round u step start q edge s pre stage output word
      (ticketView round u edge pre stage output) response ∧
    reader output.reply.queries.post.input (queryView u edge output) =
      (edge.dst (WhirProofRounds.key round stage.msg (after pre output))
        (ticketView round u edge pre stage output),shift q edge s stage output response) := by
  have len := h.1
  have init := h.2.2.2.2.1
  have hits : ∀ i, let loc := indexAt b t output.reply.queries.ordered i
      answers round edge a output.reply.queries.post.input (queryView u edge output) loc =
        response loc := by
    rw [WhirFoldAnswers.decoded round fuel edge a ok good len init]
    exact auth
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨reply,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  let endKey := WhirProofRounds.key round stage.msg (post k xs pre)
  change edge.plan slot = ⟨pointTag,endKey.length⟩ at pos
  have sub : endKey <+: reply.queries.post.input := WhirBlockAccess.point_prefix round fuel he
  have lower := (WhirAlphaPlan.reads edge.profile round fuel hx).1.trans
    ((List.prefix_append _ _).trans sub)
  suffices eq : reader reply.queries.post.input
      (view edge.profile reply.queries.post.input edge.plan u) =
      (edge.dst endKey (view edge.profile endKey edge.plan u),
        shift q edge s stage ⟨xs,reply⟩ response) from
    ⟨⟨ready _ _ _ _ good,cover,inputs round u edge.toConfig scan s pre word good hx a h,
      reader,_,hs,ready _ _ _ _ good,eq⟩,eq⟩
  rw [wired _ lower]
  unfold build
  apply Prod.ext
  · dsimp only
    rw [pos]
    simp only [← List.prefix_iff_eq_take.mp sub,prefix_view _ _ _ _ sub good]
  · exact WhirShiftBytes.reconstructed round b t edge.toConfig a slot good len init pos hx he _ _ hits

end
end FormalProof4FHE.HasteBoots.WhirDynamicAccess
