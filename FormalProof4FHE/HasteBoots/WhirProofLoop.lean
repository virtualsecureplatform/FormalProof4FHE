module
public import FormalProof4FHE.HasteBoots.WhirProofRounds

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProofLoop
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history shared)
open WhirForkExecution (Check Passed next split returned scalar sampled)
open WhirProofProgram (ensure ensured)
open WhirPublicRounds (Poly values frame Replay Loop Block message states)
open WhirSharedSumcheck (State horner boolean alphaTag)
open WhirPriorScalars (View Ready)
open WhirOodBinding (Config Root)
open WhirFoldTransfer (vertices)
open WhirCosetEvaluation (inverses)
open WhirAgreement (Cube reduce)
open scoped Classical
noncomputable section

abbrev Record (h : ℕ) := Fin h → Input × K
def challenges {h : ℕ} (out : Record h) (i : Fin h) := (out i).2

variable (profile : Digest) (round fuel : ℕ)

def execute : (h : ℕ) → (Fin h → Poly) → ℕ → Input → K → Check (Record h)
  | 0, _, _, _, _ => .pure (some Fin.elim0)
  | h+1, msg, j, pre, sigma =>
    ensure (boolean (values (msg 0)) = sigma) (
      next (scalar profile fuel alphaTag (pre ++ frame round j (msg 0))) fun x =>
      next (execute h (Fin.tail msg) (j+1) x.1 (horner (values (msg 0)) x.2)) fun xs =>
      .pure (some (Fin.cons x xs)))

def post : (h : ℕ) → Record h → Input → Input
  | 0, _, pre => pre
  | h+1, out, _ => post h (Fin.tail out) (out 0).1

def advance : (h : ℕ) → (Fin h → Poly) → Record h → State K → State K
  | 0, _, _, s => s
  | h+1, msg, out, s => advance h (Fin.tail msg) (Fin.tail out)
      (s.next (values (msg 0)) (out 0).2)

variable {b k d t g : ℕ} (cfg : Config b k d t g)
    (read : Input → View cfg.r → Replay b (d+k)) (w : World)
    (log : List Observation) (src : Root (d+k))

/-- Only the prefix reader and its prior scalar draws are supplied here.
The check of the polynomial and the alpha draw come from execute. -/
def Replayed : (h : ℕ) → (Fin h → Poly) → Record h → (Cube h → Fin (2^b) → K) →
    List K → Input → State K → Prop
  | 0, _, _, _, _, _, _ => True
  | h+1, msg, out, f, past, pre, s =>
    let key := pre ++ frame round past.length (msg 0)
    (∃ v, Ready cfg.profile key cfg.plan w v ∧ read key v = ⟨src,past,s,⟨h,f⟩⟩) ∧
      Replayed h (Fin.tail msg) (Fin.tail out) (reduce f (out 0).2)
        (past ++ [(out 0).2]) (out 0).1 (s.next (values (msg 0)) (out 0).2)

theorem loop {h : ℕ} (msg : Fin h → Poly) (out : Record h)
    (f : Cube h → Fin (2^b) → K) (past : List K) (pre : Input) (s : State K)
    (ok : Passed w log (execute cfg.profile round fuel h msg past.length pre s.sigma) out)
    (seen : Replayed round cfg read w src h msg out f past pre s) :
    Loop cfg read w log round src h f (challenges out) past pre s
      (post h out pre) (advance h msg out s) := by
  induction h generalizing past pre s with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    rw [execute] at ok
    obtain ⟨check,rest⟩ := ensured w ok
    obtain ⟨x,got,rest⟩ := split rest
    obtain ⟨xs,tail,endEq⟩ := split rest
    have eq := returned endEq
    subst out
    rw [Replayed] at seen
    simp only [Fin.cons_zero,Fin.tail_cons] at seen
    obtain ⟨⟨v,ready,found⟩,more⟩ := seen
    have ht : Passed w log (execute cfg.profile round fuel h (Fin.tail msg)
        (past ++ [x.2]).length x.1 (s.next (values (msg 0)) x.2).sigma) xs := by
      rw [List.length_append]
      exact tail
    have he : Fin.tail (challenges (Fin.cons x xs)) = challenges xs := by
      funext i
      simp [Fin.tail,challenges]
    rw [Loop,post,advance,he]
    simp only [Fin.cons_zero,Fin.tail_cons,challenges]
    exact ⟨msg 0,x.1,v,ready,found,check,sampled _ _ got,ih _ _ _ _ _ _ ht more⟩

abbrev Word (b k : ℕ) := Fin (2^b) → WhirCosetFold.Block K k

def Inputs (word : Word b k) (msg : Fin k → Poly) (out : Record k)
    (pre : Input) (s : State K) :=
  ∃ reader, cfg.states = states cfg reader ∧ cfg.msg = message ∧
    cfg.read = (fun key v => (reader key v).pending) ∧
    Replayed round cfg reader w (cfg.src word) k msg out
      (vertices (inverses cfg.w k) word) [] pre s

theorem block_ok {word : Word b k} {msg : Fin k → Poly} {out : Record k}
    {pre : Input} {s : State K}
    (ok : Passed w log (execute cfg.profile round fuel k msg 0 pre s.sigma) out)
    (inputs : Inputs round cfg w word msg out pre s) :
    Block cfg w log round word (challenges out) s (advance k msg out s) := by
  obtain ⟨reader,hs,hm,hr,h⟩ := inputs
  exact ⟨reader,pre,post k out pre,hs,hm,hr,loop round fuel cfg reader w log (cfg.src word)
    msg out _ [] pre s ok h⟩

open WhirProofRounds (Reply Message exchange ticket Replays)
open WhirSharedSumcheck (Shift)
open WhirCosetEvaluation (domain)
open WhirOpeningRows (constraints drawn)
open WhirFinalWeights (Saved save)
open WhirOodBinding (Ticket Edge Node coverage)
open WhirPublicRounds (shifts)

def indexAt (bits count : ℕ) (xs : List ℕ) (i : Fin count) : Fin (2^bits) :=
  ⟨xs[i.val]?.getD 0 % 2^bits,Nat.mod_lt _ (by positivity)⟩

theorem indexed (f : Fin t → Fin (2^b)) :
    indexAt b t ((List.ofFn f).map Fin.val) = f := by
  funext i
  apply Fin.ext
  simp [indexAt,i.isLt,Nat.mod_eq_of_lt (f i).isLt]

def update (omega : K) (b k d t : ℕ) (msg : Message) (reply : Reply)
    (response : Fin (2^b) → K) (e : State K) : Shift :=
  let loc := indexAt b t reply.queries.ordered
  ⟨d,t+1,Fin.cons reply.z (fun i => domain (omega^(2^k)) b (loc i)),
   Fin.cons (WhirMultiProof.extValue msg.ood) (fun i => response (loc i)),e⟩

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (edge : Edge S R q b k d t g)

structure Stage (k : ℕ) where
  checks : Fin k → Poly
  msg : Message

structure Output (k : ℕ) where
  trace : Record k
  reply : Reply

variable (s : State K) (pre : Input) (stage : Stage k) (out : Output k)

def after := post k out.trace pre

def roundProgram (opening : List ℕ → Check Unit) : Check (Output k) :=
  next (execute edge.profile round fuel k stage.checks 0 pre s.sigma) fun recs =>
  next (exchange edge.profile round fuel b t g stage.msg (post k recs pre)) fun rep =>
  next (opening rep.queries.unique) fun _ => .pure (some ⟨recs,rep⟩)

def chosen (word : Word b k) (v : View edge.r) :=
  ticket q edge round stage.msg (after pre out) out.reply word (challenges out.trace) v

theorem update_eq (word : Word b k) (v : View edge.r) (response : Fin (2^b) → K)
    (ok : Passed w log (exchange edge.profile round fuel b t g stage.msg (after pre out)) out.reply) :
    update edge.w b k d t stage.msg out.reply response s =
      constraints edge.w (chosen round q edge pre stage out word v) w t d response s := by
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨queries,hq,rest⟩ := split rest
  obtain ⟨x,_,ret⟩ := split rest
  have he : queries = out.reply.queries := congrArg WhirProofRounds.Reply.queries (returned ret)
  have order := (WhirProofRounds.drawn hq).2.2.2.1
  rw [he,WhirJointQueries.positions_eq] at order
  rw [update,order,indexed]
  rfl

def shift (response : Fin (2^b) → K) :=
  update edge.w b k d t stage.msg out.reply response (advance k stage.checks out.trace s)

def node (v : View edge.r) (response : Fin (2^b) → K) : Node d :=
  ⟨edge.dst (WhirProofRounds.key round stage.msg (after pre out)) v,
    (shift q edge s stage out response).next out.reply.gamma⟩

def saved (response : Fin (2^b) → K) : Saved K :=
  save (shift q edge s stage out response) out.reply.gamma

def Prefix (word : Word b k) (v : View edge.r) (response : Fin (2^b) → K) :=
  let a := chosen round q edge pre stage out word v
  Ready edge.profile a.pre edge.plan w v ∧
  coverage step start q edge.dst edge.pick t a w ∧
  Inputs round edge.toConfig w word stage.checks out.trace pre s ∧
  ∃ reader view, edge.shifts = shifts edge reader ∧
    Ready edge.profile out.reply.queries.post.input edge.plan w view ∧
    reader out.reply.queries.post.input view =
      (edge.dst a.pre v,shift q edge s stage out response)

theorem segment (word : Word b k) (v : View edge.r) (response : Fin (2^b) → K)
    {opening : List ℕ → Check Unit}
    (ok : Passed w (history step q start w).2
      (roundProgram round fuel q edge s pre stage opening) out)
    (seen : Prefix round w step start q edge s pre stage out word v response) :
    let log := (history step q start w).2
    let a := chosen round q edge pre stage out word v
    let e := advance k stage.checks out.trace s
    Passed w log (exchange edge.profile round fuel b t g stage.msg (after pre out)) out.reply ∧
    Passed w log (opening out.reply.queries.unique) () ∧
    Replays step start q w edge round out.reply a s e response ∧
    node round q edge s pre stage out v response =
      WhirOpeningRows.destination w t edge a e response out.reply.gamma ∧
    saved q edge s stage out response = save (constraints edge.w a w t d response e) out.reply.gamma := by
  obtain ⟨recs,loopOk,rest⟩ := split ok
  obtain ⟨rep,ex,rest⟩ := split rest
  obtain ⟨_,auth,ret⟩ := split rest
  have eq := returned ret
  subst out
  intro log a e
  obtain ⟨ready,cover,inputs,reader,view,cfgEq,prior,readEq⟩ := seen
  have hs := update_eq round fuel w log q edge e pre stage ⟨recs,rep⟩ word v response ex
  refine ⟨ex,auth,⟨ready,cover,block_ok round fuel _ w log loopOk inputs,
    reader,view,cfgEq,prior,?_⟩,?_,?_⟩
  · exact readEq.trans (congrArg (fun x => (_,x)) hs)
  · rw [node,shift,hs]
    rfl
  · rw [saved,shift,hs]

open WhirOodBinding (Auxiliary)
open WhirSharedPath (Instance initialState sourceWord)
open WhirBatchBridge (Data)
open WhirMultiProof (Cache extWord extValue)
open WhirAuthenticatedChain (Slot snapshot)
open WhirOpeningRows (value extValueAt)
open WhirProofProgram (Base prepare base)
open WhirProofRounds (Opening authenticate)
open WhirGroupSlots (Table)

variable (aux : Auxiliary S R q g) (inst : Instance) (old : Cache) (data : Data) (beta eta : K)

def startResponse (op : Base) (a : Output 2) :=
  value aux.first.w eta (challenges a.trace)
    (op.blocks a.reply.queries.unique) (op.mask a.reply.queries.unique)

theorem initial (st : Stage 2) (a : Output 2) (op : Base) (tab : Table) (v : View aux.first.r)
    (setup : Passed w (history step q start w).2
      (prepare inst.groups inst.commitments op.paths.length) tab)
    (ok : Passed w (history step q start w).2
      (roundProgram 0 fuel q aux.first (initialState inst data beta eta) pre st
        (fun js => base inst.groups inst.commitments inst.maskRoot tab js op)) a)
    (seen : Prefix 0 w step start q aux.first (initialState inst data beta eta) pre st a
      (sourceWord inst old eta) v (startResponse q aux eta op a)) :
    let response := startResponse q aux eta op a
    let state := initialState inst data beta eta
    WhirFinalPath.First step start q w aux inst old data beta eta
      (node 0 q aux.first state pre st a v response) (List.ofFn (challenges a.trace))
      (saved q aux.first state st a response) := by
  obtain ⟨ex,auth,replay,hn,hs⟩ := segment 0 fuel w step start q aux.first
    _ pre st a _ v _ ok seen
  intro response state
  rw [hn,hs]
  exact WhirProofRounds.first step start q w fuel st.msg (after pre a) a.reply aux inst old
    data beta eta (challenges a.trace) _ v tab op setup ex auth replay

def responseAt (op : Opening k) (i : Fin (2^b)) :=
  WhirCosetFold.fold (inverses edge.w k i) k
    (fun j => extValue (WhirProofRounds.values op out.reply.queries.unique i.val j))
    (challenges out.trace)

variable (slots : Fin 8 → Slot S R)
theorem middle (op : Opening k) (ctx root : Digest) (src : Node (d+k)) (v : View edge.r)
    {i : Fin 8} (mark : snapshot step start q (slots i) w = ⟨ctx,root,old,b⟩)
    (link : src.root = edge.src (extWord ctx round old root b k))
    (ok : Passed w (history step q start w).2
      (roundProgram round fuel q edge src.state pre stage
        (fun js => authenticate ctx root round b js op)) out)
    (seen : Prefix round w step start q edge src.state pre stage out
      (extWord ctx round old root b k) v (responseAt q edge out op)) :
    let response := responseAt q edge out op
    WhirFinalPath.Middle step start q slots w edge round ctx src
      (node round q edge src.state pre stage out v response) (List.ofFn (challenges out.trace))
      (saved q edge src.state stage out response) := by
  obtain ⟨ex,auth,replay,hn,hs⟩ := segment round fuel w step start q edge
    _ pre stage out _ v _ ok seen
  intro response
  rw [hn,hs]
  exact WhirProofRounds.middle step start q slots w edge round fuel stage.msg (after pre out)
    out.reply ctx root old (challenges out.trace) src _ v op mark link ex auth replay

structure Proof where
  initial : Stage 2
  second : Stage 3
  third : Stage 3
  terminal : Fin 1 → Poly
  firstPath : Base
  secondPath : Opening 3
  thirdPath : Opening 3
  final : WhirProofRounds.Final

end
end FormalProof4FHE.HasteBoots.WhirProofLoop
