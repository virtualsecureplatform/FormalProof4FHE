module
public import FormalProof4FHE.HasteBoots.WhirAlphaReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirBlockAccess
open NativeRootMessage (Digest)
open NativeTranscript InputIndexedOracle
open WhirProofLoop (execute post Record challenges Inputs Word)
open WhirForkExecution (Passed split returned sampled)
open WhirPriorScalars (Ready View back stop truncate stable Request)
open WhirPublicRounds (Poly Replay message states)
open WhirSharedSumcheck (State)
open WhirAlphaPlan (plan earlier)
open WhirGoldFour (K)
open WhirOodBinding (Config Edge)
open WhirFoldTransfer (vertices)
open WhirCosetEvaluation (inverses)
noncomputable section

variable {pr : Digest} {r b k d t g : ℕ} {u : World} {log : List Observation}
    {key whole : Input} {requests : Fin r → Request} {v z : View r}

theorem unique (a : Ready pr key requests u v) (b : Ready pr key requests u z) : v = z := by
  obtain ⟨n,h⟩ := stable pr key requests u v a
  obtain ⟨m,f⟩ := stable pr key requests u z b
  exact (h _ (le_max_left n m)).symm.trans (f _ (le_max_right n m))

theorem prior (a : Ready pr whole requests u v) (sub : key <+: whole) :
    Ready pr key requests u (back pr requests key.length v) := by
  have hit := truncate pr a key.length sub.length_le
  rw [← List.prefix_iff_eq_take.mp sub] at hit
  exact hit

theorem clip (a : Ready pr whole requests u v) (sub : key <+: whole)
    (b : Ready pr key requests u z) : back pr requests key.length v = z :=
  unique (prior a sub) b

variable (round : ℕ) (cfg : Config b k d t g)

/-- A block can use a larger schedule containing the earlier and later scalar requests. -/
structure Layout where
  offset : ℕ
  idx : Fin k → Fin cfg.r
  slots : ∀ i, cfg.plan (idx i) = plan cfg.profile round k 0 offset i
  init : Input → View cfg.r → Word b k × State K

def read (a : Layout round cfg) (key : Input) (v : View cfg.r) : Replay b (d+k) :=
  let start := a.init (key.take a.offset) (back cfg.profile cfg.plan a.offset v)
  WhirAlphaReader.scan cfg.profile round (cfg.src start.1) key k a.offset (fun i => v (a.idx i))
    (vertices (inverses cfg.w k) start.1) [] start.2

def Start (pre : Input) (v : View cfg.r) (word : Word b k) (s : State K) :=
  ∃ a : Layout round cfg, a.offset = pre.length ∧
    cfg.states = states cfg (read round cfg a) ∧ cfg.msg = message ∧
    cfg.read = (fun key w => (read round cfg a key w).pending) ∧
    a.init pre (back cfg.profile cfg.plan pre.length v) = (word,s)

variable (fuel : ℕ) {msg : Fin k → Poly} {out : Record k} {pre : Input} {s : State K}
    {word : Word b k}

theorem inputs {view : View cfg.r}
    (ok : Passed u log (execute cfg.profile round fuel k msg 0 pre s.sigma) out)
    (top : post k out pre <+: whole) (ready : Ready cfg.profile whole cfg.plan u view)
    (init : Start round cfg pre view word s) :
    Inputs round cfg u word msg out pre s := by
  obtain ⟨a,len,hs,hm,hr,start⟩ := init
  refine ⟨_,hs,hm,hr,?_⟩
  apply WhirAlphaReader.replay round cfg fuel _ _ _ _ _ _ _ _ ok
  intro key lower upper
  let w := back cfg.profile cfg.plan key.length view
  have hit : Ready cfg.profile key cfg.plan u w := prior ready (upper.trans top)
  have proj : Ready cfg.profile key (plan cfg.profile round k 0 pre.length) u
      (fun i => w (a.idx i)) := by
    intro i
    rw [← len,← a.slots i]
    exact hit _
  have alpha := unique proj (earlier cfg.profile round fuel ok upper)
  have small := clip hit lower (prior ready (lower.trans (upper.trans top)))
  refine ⟨w,hit,?_⟩
  unfold read
  rw [len,← List.prefix_iff_eq_take.mp lower,small,start,alpha]
  rfl

open WhirProofRounds (exchange drawn Reply Message afterPoint)
open WhirJointQueries (afterNonce seedPhase)

theorem bytes (tr : Transcript) (tag : Input) (n : ℕ) (w : World) :
    tr.input <+: (challengeBytes w tr tag n).run.1.2.input :=
  (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem point_prefix {reply : Reply} {m : Message}
    (ok : Passed u log (exchange pr round fuel b t g m pre) reply) :
    WhirProofRounds.key round m pre <+: reply.queries.post.input := by
  obtain ⟨x,hx,rest⟩ := split ok
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨seed,_,_,_,eq⟩ := drawn ha
  change _ <+: a.post.input
  rw [eq]
  have point := (WhirGateLoop.receipt (sampled pr fuel hx)).2
  let tr := afterPoint pr round m x.1
  have init : x.1 <+: tr.input := List.prefix_append _ _
  have nonce : a.seed.2.input <+: (afterNonce a.seed m.nonce).input := List.prefix_append _ _
  have take : tr.input <+: a.seed.2.input := by rw [seed]; exact bytes _ _ _ _
  exact point.trans (init.trans (take.trans (nonce.trans (bytes _ _ _ _))))
open WhirProofLoop (Stage Output chosen shift Prefix roundProgram)
open WhirOodBinding (coverage)
open WhirPublicRounds (shifts)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (edge : Edge S R q b k d t g)
    (state : State K) (initial : Input) (stage : Stage k) (output : Output k)
    (source : Word b k) (view : View edge.r) (response : Fin (2^b) → K)

def pointView :=
  back edge.profile edge.plan
    (WhirProofRounds.key round stage.msg (post k output.trace initial)).length view

def Boundary (w : World) :=
  let v := pointView round q edge initial stage output view
  let a := chosen round q edge initial stage output source v
  Ready edge.profile output.reply.queries.post.input edge.plan w view ∧
  Start round edge.toConfig initial view source state ∧
  coverage step start q edge.dst edge.pick t a w ∧
  ∃ reader, edge.shifts = shifts edge reader ∧
    reader output.reply.queries.post.input view =
      (edge.dst a.pre v,shift q edge state stage output response)

theorem phase {opening : List ℕ → WhirForkExecution.Check Unit}
    (ok : Passed u log (roundProgram round fuel q edge state initial stage opening) output)
    (boundary : Boundary round step start q edge state initial stage output source view response u) :
    Prefix round u step start q edge state initial stage output source
      (pointView round q edge initial stage output view) response := by
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨reply,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨ready,init,cover,reader,cfg,readEq⟩ := boundary
  have sub := point_prefix round fuel he
  refine ⟨prior ready sub,cover,?_,reader,view,cfg,ready,readEq⟩
  exact inputs round edge.toConfig fuel hx ((List.prefix_append _ _).trans sub) ready init
end
end FormalProof4FHE.HasteBoots.WhirBlockAccess
