module
public import FormalProof4FHE.HasteBoots.WhirProofProgram

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProofRounds
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history shared)
open WhirForkExecution (Check Passed next split returned)
open WhirProofProgram (ensure ensured hash verify verified)
open WhirJointQueries (Seed Nonce afterNonce powInput seedPhase positions)
open WhirMachinePrefixes (powPass)
open WhirMultiProof (Quartic ext extValue extWord Cache)
open WhirAuthenticatedChain (Slot snapshot)
open WhirFinalWeights (Saved lhs rebuild)
open WhirCosetEvaluation (inverses domain powEval)
open WhirCosetFold (fold)
noncomputable section

variable {A : Type} {w : World} {log : List Observation}

def request (p : OracleProgram.Program A) : Check A :=
  OracleProgram.bind p fun x => .pure (some x)

theorem result {p : OracleProgram.Program A} {a : A} (ok : Passed w log (request p) a) :
    (OracleProgram.run p (shared w)).run.1 = a := by
  simp only [Passed,request,OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run,
    CanonicalTranscriptSampler.run_pure,Option.some.injEq] at ok
  exact ok.1

structure Queries where
  seed : Seed
  ordered : List ℕ
  post : Transcript

def Queries.unique (a : Queries) := a.ordered.mergeSort.dedup

def draw (tr : Transcript) (nonce : Nonce) (g bits num : ℕ) : Check Queries :=
  next (request (NativeTranscriptProgram.challengeBytes tr (utf8 "WHIR PoW seed v1") 32)) fun s =>
    next (hash (powInput s nonce)) fun d =>
      ensure (d 0 = 0 ∧ d 1 = 0 ∧ (d 2).val < 2^(24-g))
        (next (request (NativeTranscriptProgram.challengeBytes (afterNonce s nonce)
          (utf8 "WHIR coset queries v1") (num*8))) fun x =>
            .pure (some ⟨s,NativeIndexRequest.ordered (2^bits) num x.1,x.2⟩))

theorem drawn {tr : Transcript} {nonce : Nonce} {g bits num : ℕ} {a : Queries}
    (ok : Passed w log (draw tr nonce g bits num) a) :
    a.seed = (seedPhase tr w).run.1 ∧ a.seed.1.length = 32 ∧
    powPass (2^(24-g)) (block w (powInput a.seed nonce) 0 64) ∧
    a.ordered = positions a.seed nonce bits num w ∧
    a.post = (challengeBytes w (afterNonce a.seed nonce)
      (utf8 "WHIR coset queries v1") (num*8)).run.1.2 := by
  obtain ⟨s,hs,rest⟩ := split ok
  obtain ⟨d,hd,rest⟩ := split rest
  obtain ⟨hp,rest⟩ := ensured w rest
  obtain ⟨x,hx,ret⟩ := split rest
  have he := returned ret
  have seed : (seedPhase tr w).run.1 = s := result hs
  have digest : block w (powInput s nonce) 0 64 = d := Option.some.inj hd.1
  have data : (challengeBytes w (afterNonce s nonce)
      (utf8 "WHIR coset queries v1") (num*8)).run.1 = x := result hx
  subst a x
  refine ⟨seed.symm,?_,?_,rfl,rfl⟩
  · change s.1.length = 32
    rw [← seed]
    exact List.length_ofFn
  · change powPass _ (block w (powInput s nonce) 0 64)
    rw [digest]
    exact hp

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (slots : Fin 8 → Slot S R) (u : World) {b k : ℕ}

structure Opening (k : ℕ) where
  blocks : List (Fin (2^k) → Quartic)
  path : List Digest

def values (op : Opening k) (js : List ℕ) (i : ℕ) :=
  op.blocks[js.idxOf i]?.getD 0

def authenticate (ctx root : Digest) (round b : ℕ) (js : List ℕ) (op : Opening k) : Check Unit :=
  ensure (op.blocks.length = js.length)
    (verify (fun i => ext ctx round i) (values op js) root b js op.path)

theorem position {ctx root : Digest} {round : ℕ} {js : List ℕ} {op : Opening k}
    (ok : Passed u log (authenticate ctx root round b js op) ()) (j : Fin js.length) :
    op.blocks[j.val]? = some (values op js js[j.val]) := by
  obtain ⟨size,pass⟩ := ensured u ok
  obtain ⟨_,_,check⟩ := split pass
  have distinct : js.Nodup := (ensured u check).1.2.2.2.1.imp (fun h => Nat.ne_of_lt h)
  have lt : j.val < op.blocks.length := by rw [size]; exact j.isLt
  simp [values,distinct.idxOf_getElem j,List.getElem?_eq_getElem lt]

theorem auth {ctx root : Digest} {round : ℕ} {js : List ℕ} {op : Opening k}
    (ok : Passed u (history step q start u).2 (authenticate ctx root round b js op) ()) :
    WhirMultiProof.Verified (fun i => ext ctx round i) (values op js)
      (WhirMerkleCache.cache step start q u) root b js op.path :=
  verified step start q u (ensured u ok).2

theorem from_slot {ctx root : Digest} {round : ℕ} {js : List ℕ} {op : Opening k}
    {old : Cache} {i : Fin 8}
    (mark : snapshot step start q (slots i) u = ⟨ctx,root,old,b⟩)
    (ok : Passed u (history step q start u).2 (authenticate ctx root round b js op) ()) :
    WhirSharedPath.VerifiedExt step start q slots u round ctx (extWord ctx round old root b k)
      (values op js) js := ⟨i,old,root,op.path,mark,rfl,auth step start q u ok⟩

open WhirOodBinding (Auxiliary Node)
open WhirFoldTransfer (Attempt covered)
open WhirSharedSumcheck (State)
open WhirGateWire (scalar)
open WhirMultiProof (array)

structure Final where
  poly : Fin 64 → Quartic
  nonce : Nonce
  opening : Opening 1

def target (p : Final) (j : ℕ) :=
  if h : j < 64 then extValue (p.poly ⟨j,h⟩) else 0

def commit (p : Final) (tr : Transcript) :=
  appendBytes tr (utf8 "WHIR final poly v1") (NativeUsizeMessage.encode 64 ++ array scalar p.poly)

abbrev compareAt (p : Final) (omega : K) (alpha : Fin 1 → K)
    (js : List ℕ) (i : Fin (2^13)) :=
  fold (inverses omega 1 i) 1 (fun j => extValue (values p.opening js i.val j)) alpha =
    powEval 6 (target p) (domain (omega^(2^1)) 13 i)

open scoped Classical in
def compareAll (p : Final) (omega : K) (alpha : Fin 1 → K)
    (js : List ℕ) (j : ℕ) : Check Unit :=
  if h : j < 2^13 then ensure (compareAt p omega alpha js ⟨j,h⟩) (.pure (some ()))
  else .pure none

theorem compared {p : Final} {omega : K} {alpha : Fin 1 → K} {js : List ℕ}
    (ok : Passed w log (WhirProofProgram.each (compareAll p omega alpha js) js) ()) :
    ∀ j ∈ js, ∃ i : Fin (2^13), i.val = j ∧
      fold (inverses omega 1 i) 1 (fun l => extValue (values p.opening js j l)) alpha =
        powEval 6 (target p) (domain (omega^(2^1)) 13 i) := by
  intro j hj
  have hit := WhirProofProgram.each_ok w ok j hj
  unfold compareAll at hit
  split at hit
  next h => exact ⟨⟨j,h⟩,rfl,(ensured w hit).1⟩
  · exact (WhirProofProgram.rejected w hit).elim

def accumulate (p : Final) (weight : ℕ → K) (n : ℕ) :=
  (List.range n).foldl (fun acc i => acc + target p i * weight i) 0

theorem accumulated (p : Final) (weight : ℕ → K) (n : ℕ) :
    accumulate p weight n = ∑ i ∈ Finset.range n, target p i * weight i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    simp only [accumulate,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

variable {g : ℕ}

open scoped Classical in
def finish (tr : Transcript) (p : Final) (ctx root : Digest) (g : ℕ)
    (omega : K) (alpha : Fin 1 → K) (weight : ℕ → K) (sigma : K) : Check Unit :=
  next (draw (commit p tr) p.nonce g 13 34) fun a =>
  next (authenticate ctx root 3 13 a.unique p.opening) fun _ =>
  next (WhirProofProgram.each (compareAll p omega alpha a.unique) a.unique) fun _ =>
    ensure (accumulate p weight 64 = sigma) (.pure (some ()))

def attempt (tr : Transcript) (p : Final) (ctx root : Digest) (old : Cache)
    (alpha : Fin 1 → K) : Attempt 13 1 :=
  ⟨(seedPhase (commit p tr) u).run.1,p.nonce,extWord ctx 3 old root 13 1,alpha,target p⟩

theorem last (aux : Auxiliary S R q g) (src : Node 7) (e : State K)
    (tr : Transcript) (p : Final) (ctx root : Digest) (old : Cache)
    (alpha : Fin 1 → K) (weight : ℕ → K) (x y z : List K) (A B C : Saved K)
    {i : Fin 8} (mark : snapshot step start q (slots i) u = ⟨ctx,root,old,13⟩)
    (eq : src.root = aux.last.src (extWord ctx 3 old root 13 1))
    (loop : WhirPublicRounds.Block aux.last u (history step q start u).2 3
      (extWord ctx 3 old root 13 1) alpha src.state e)
    (cover : covered step start q aux.pick 34 (attempt u tr p ctx root old alpha) u)
    (ok : Passed u (history step q start u).2 (finish tr p ctx root g aux.last.w alpha
      (rebuild (x ++ y ++ z ++ List.ofFn alpha) weight A B C) e.sigma) ()) :
    WhirFinalPath.Last step start q slots u aux ctx src weight x y z A B C := by
  obtain ⟨a,drawOk,rest⟩ := split ok
  obtain ⟨_,authOk,rest⟩ := split rest
  obtain ⟨_,points,dot⟩ := split rest
  obtain ⟨seed,len,pow,order,_⟩ := drawn drawOk
  let ticket := attempt u tr p ctx root old alpha
  have js : (positions ticket.seed ticket.nonce 13 34 u).mergeSort.dedup = a.unique := by
    change (positions (seedPhase (commit p tr) u).run.1 p.nonce 13 34 u).mergeSort.dedup = _
    rw [← seed,← order]
    rfl
  have seedEq : ticket.seed = a.seed := seed.symm
  refine ⟨ticket,e,values p.opening a.unique,eq,loop,cover,?_,?_,?_,?_,?_⟩
  · rw [seedEq]; exact len
  · rw [seedEq]; exact pow
  · rw [js]
    exact from_slot step start q slots u mark authOk
  · rw [js]
    exact compared points
  · have checked := (ensured u dot).1
    rw [accumulated] at checked
    exact checked


open WhirSharedSumcheck (gammaTag)
open WhirOodBinding (pointTag Ticket Edge coverage)
open WhirPriorScalars (Ready View)
open WhirGateWire (ordinal)
open WhirForkExecution (sampled)
open WhirOpeningRows (unique constraints destination extValueAt value)
open WhirPublicRounds (Block Public shifts)
open WhirFinalWeights (save)

structure Message where
  nextRoot : Digest
  ood : Quartic
  nonce : Nonce

def key (round : ℕ) (msg : Message) (pre : Input) :=
  pre ++ TranscriptFrame.encode ⟨1,utf8 "WHIR round root v1",
    ordinal (round+1) ++ List.ofFn msg.nextRoot⟩

def afterPoint (pr : Digest) (round : ℕ) (msg : Message) (post : Input) :=
  appendBytes ⟨post,pr⟩ (utf8 "WHIR ood eval v1")
    (ordinal (round+1) ++ WhirGateWire.scalar msg.ood)

structure Reply where
  z : K
  queries : Queries
  gamma : K
  post : Input

def exchange (pr : Digest) (round fuel bits num g : ℕ) (msg : Message) (pre : Input) :
    Check Reply :=
  next (WhirForkExecution.scalar pr fuel pointTag (key round msg pre)) fun z =>
    next (draw (afterPoint pr round msg z.1) msg.nonce g bits num) fun a =>
    next (WhirForkExecution.scalar pr fuel gammaTag a.post.input) fun x =>
      .pure (some ⟨z.2,a,x.2,x.1⟩)

variable {d t : ℕ} (edge : Edge S R q b k d t g)
    (round fuel : ℕ) (msg : Message) (pre : Input) (reply : Reply)

def ticket (word : Fin (2^b) → WhirCosetFold.Block K k) (alpha : Fin k → K)
    (v : View edge.r) : Ticket edge.r b k :=
  ⟨reply.queries.seed,msg.nonce,word,alpha,key round msg pre,v,reply.z,extValue msg.ood⟩

def Replays (a : Ticket edge.r b k) (s e : State K) (response : Fin (2^b) → K) :=
  Ready edge.profile a.pre edge.plan u a.view ∧
  coverage step start q edge.dst edge.pick t a u ∧
  Block edge.toConfig u (history step q start u).2 round a.word a.alpha s e ∧
  ∃ read v, edge.shifts = shifts edge read ∧
    Ready edge.profile reply.queries.post.input edge.plan u v ∧
    read reply.queries.post.input v =
      (edge.dst a.pre a.view,constraints edge.w a u t d response e)

theorem exchanged (word : Fin (2^b) → WhirCosetFold.Block K k) (alpha : Fin k → K)
    (v : View edge.r) (s e : State K) (response : Fin (2^b) → K)
    (ok : Passed u (history step q start u).2
      (exchange edge.profile round fuel b t g msg pre) reply)
    (replay : Replays step start q u edge round reply
      (ticket q edge round msg pre reply word alpha v) s e response) :
    Public u round step start edge (ticket q edge round msg pre reply word alpha v)
      s e response reply.gamma ∧
      unique (ticket q edge round msg pre reply word alpha v) u t = reply.queries.unique := by
  obtain ⟨point,hp,rest⟩ := split ok
  obtain ⟨queries,hq,rest⟩ := split rest
  obtain ⟨x,hx,ret⟩ := split rest
  have he := returned ret
  subst reply
  obtain ⟨_,len,pow,order,_⟩ := drawn hq
  obtain ⟨ready,cover,loop,read,v',cfg,prev,eq⟩ := replay
  refine ⟨⟨⟨len,pow⟩,ready,⟨point.1,sampled _ _ hp⟩,cover,loop,
    ⟨read,queries.post.input,x.1,v',cfg,prev,eq,sampled _ _ hx⟩⟩,?_⟩
  simp only [unique,ticket,Queries.unique,order]

open WhirProofProgram (Base prepare base)
open WhirSharedPath (Instance sourceWord initialState)
open WhirBatchBridge (Data)
open WhirGroupSlots (Table)

theorem first (aux : Auxiliary S R q g) (inst : Instance) (old : Cache)
    (data : Data) (beta eta : K) (alpha : Fin 2 → K) (e : State K)
    (v : View aux.first.r) (table : Table) (op : Base)
    (setup : Passed u (history step q start u).2
      (prepare inst.groups inst.commitments op.paths.length) table)
    (ok : Passed u (history step q start u).2
      (exchange aux.first.profile 0 fuel 15 106 g msg pre) reply)
    (opened : Passed u (history step q start u).2
      (base inst.groups inst.commitments inst.maskRoot table reply.queries.unique op) ())
    (replay : Replays step start q u aux.first 0 reply
      (ticket q aux.first 0 msg pre reply (sourceWord inst old eta) alpha v)
      (initialState inst data beta eta) e (value aux.first.w eta alpha (op.blocks reply.queries.unique) (op.mask reply.queries.unique))) :
    let a := ticket q aux.first 0 msg pre reply (sourceWord inst old eta) alpha v
    let response := value aux.first.w eta alpha (op.blocks reply.queries.unique) (op.mask reply.queries.unique)
    WhirFinalPath.First step start q u aux inst old data beta eta
      (destination u 106 aux.first a e response reply.gamma) (List.ofFn alpha)
      (save (constraints aux.first.w a u 106 13 response e) reply.gamma) := by
  intro a response
  obtain ⟨pub,eq⟩ := exchanged step start q u aux.first 0 fuel msg pre reply _ _ _ _ _ _ ok replay
  refine ⟨a,e,reply.gamma,op.blocks reply.queries.unique,op.mask reply.queries.unique,table,rfl,rfl,?_,rfl,rfl,pub⟩
  rw [eq]
  exact WhirProofProgram.base_ok step start q u setup opened

theorem middle (ctx root : Digest) (old : Cache) (alpha : Fin k → K)
    (src : Node (d+k)) (e : State K) (v : View edge.r) (op : Opening k)
    {i : Fin 8} (mark : snapshot step start q (slots i) u = ⟨ctx,root,old,b⟩)
    (link : src.root = edge.src (extWord ctx round old root b k))
    (ok : Passed u (history step q start u).2
      (exchange edge.profile round fuel b t g msg pre) reply)
    (opened : Passed u (history step q start u).2
      (authenticate ctx root round b reply.queries.unique op) ())
    (replay :
      let a := ticket q edge round msg pre reply (extWord ctx round old root b k) alpha v
      Replays step start q u edge round reply a src.state e
        (extValueAt t edge a (values op reply.queries.unique))) :
    let a := ticket q edge round msg pre reply (extWord ctx round old root b k) alpha v
    let response := extValueAt t edge a (values op reply.queries.unique)
    WhirFinalPath.Middle step start q slots u edge round ctx src
      (destination u t edge a e response reply.gamma) (List.ofFn alpha)
      (save (constraints edge.w a u t d response e) reply.gamma) := by
  intro a response
  obtain ⟨pub,eq⟩ := exchanged step start q u edge round fuel msg pre reply _ _ _ _ _ _ ok replay
  refine ⟨a,e,reply.gamma,values op reply.queries.unique,link,rfl,?_,rfl,rfl,pub⟩
  rw [eq]
  exact from_slot step start q slots u mark opened

end
end FormalProof4FHE.HasteBoots.WhirProofRounds
