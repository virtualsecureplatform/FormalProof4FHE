module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarSegment
public import FormalProof4FHE.HasteBoots.WhirHonestMainSelection
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSumcheck

@[expose] public section
/-! Retain the actual framed seed alongside the ticket used for backward
transport. A length bound alone cannot exclude a previous field receipt. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMainChain
open WhirHonestAdaptivePrefix (Framed)
open WhirHonestAdaptiveSumcheck (extend)
open WhirJointQueries (queryInput)
section
open WhirGoldFour (K)
open WhirCandidateLedger (Slot)
open WhirFoldTransfer WhirCosetEvaluation WhirPriorScalars
open WhirOodBinding (Root Node Ticket source attempt BlockTrace NextCheck cap put row)
open WhirSharedSumcheck (Shift State)
open WhirClassicalRounds (Certificate)
open WhirJointQueries (Log)
open WhirCosetFold (Block)
open Finset MeasureTheory InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {S R : Type} {b k d r t g : ℕ} {agr : ℚ}
    (profile : Digest) (plan : Fin r → Request)
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

open WhirMainFold (Edge)
open WhirSharedMachine (history)
open WhirOodBinding (Config)

def Folded (c : Edge S R q b k d t g) (u : World) (a : Ticket c.r b k) (s e : State K) :=
  WhirHonestScalarLoop.Block c.profile (WhirProbeBack.reader q c).toReader u
    (history step q start u).2 (c.src a.word) c.w a.word a.alpha s e

def Next (c : Edge S R q b k d t g) (u : World) (a : Ticket c.r b k) (e next : State K) :=
  let dst := c.dst a.pre a.view
  ∀ i, dst.near (row dst i) → ∃ s γ,
    WhirOodBinding.Receipt step start q c.profile c.plan c.dst c.pick c.read c.w t g u a s ∧
    WhirHonestScalarLoop.Shifted c.profile u (history step q start u).2
      (WhirProbeBack.reader q c) i s γ ∧
    s.base = put e (row dst i) ∧ s.next γ = put next (row dst i)

def Connects (c : Edge S R q b k d t g) (u : World) (x : Node (d+k)) (y : Node d) :=
  ∃ (a : Ticket c.r b k) (e : State K),
    Framed u a.seed ∧ 728 < (queryInput a.seed a.nonce t).length ∧
    x.root = c.src a.word ∧ y.root = c.dst a.pre a.view ∧
    BlockTrace step start q c.profile c.plan c.states c.msg u (c.src a.word) a.alpha x.state e ∧
    Folded step start q c u a x.state e ∧ Next step start q c u a e y.state

variable (lastPick : Fin (q+1) → Log (S ⊕ R) → Attempt b k)

def Ends (c : Config b k d t g) (u : World) (x : Node (d+k)) :=
  ∃ (a : Attempt b k) (e : State K),
    Framed u a.seed ∧ 728 < (queryInput a.seed a.nonce t).length ∧ x.root = c.src a.word ∧
    BlockTrace step start q c.profile c.plan c.states c.msg u (c.src a.word) a.alpha x.state e ∧
    WhirHonestScalarLoop.Block c.profile (WhirHonestScalarSegment.terminalReader c) u
      (history step q start u).2 (c.src a.word) c.w a.word a.alpha x.state e ∧
    covered step start q lastPick t a u ∧
    Draws c.profile c.plan c.read u (history step q start u).2 k
      (vertices (inverses c.w k) a.word) a.alpha ∧
    valid c.w d t g a u ∧ (put e a.target).Correct

def Chain (pr : Digest) (grind : g = 17 ∨ g = 18) (a : WhirMainInner.Readers S R q)
    (u : World) (x : Node 18) :=
  let cfg := WhirMainInner.schedule pr grind a
  ∃ (y : Node 17) (z : Node 13) (l : Node 9),
    Connects step start q cfg.first u x y ∧
    Connects step start q cfg.second u y z ∧
    Connects step start q (WhirMainChecks.third pr grind a) u z l ∧
    Ends step start q cfg.pick cfg.last u l

end
end

section
open WhirGoldFour (K)
open WhirCosetEvaluation (inverses)
open WhirCosetFold (fold)
open WhirSharedSumcheck (State gammaTag)
open WhirOodBinding (Ticket Node put row BlockTrace coverage pointTag)
open WhirOpeningRows (constraints linked drawn unique)
open WhirPriorScalars (Ready View)
open WhirMainInner (Batch corrected)
open WhirFoldTransfer (layout vertices Draws)
open WhirSharedMachine (shared history)
open WhirMultiProof (Quartic extValue)
open WhirVeilWire (Sound blocks response cell index Proof points message)
open WhirMainStages (tailOf)
open WhirAuxLinear (poly)
open WhirProofRounds (Queries draw)
open InputIndexedOracle NativeTranscript
noncomputable section
open WhirMainFold (Edge)
variable {S R : Type} {q g b k d n : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (c : Edge S R q b k d n g) (w : World) (a : Ticket c.r b k)
open WhirMainInner (Readers schedule node initial)
open NativeRootMessage (Digest)
open WhirVeilFirst (Trace expected nextNode)
theorem connects {initial last : State K} {gamma : K} {tr : Transcript} {out : Queries}
    {shift : Input} {view : View c.r}
    (head : tr.input.head? = some 0)
    (run : Trace step start c w a initial last gamma tr out shift view)
    (folded : Folded step start q c w a initial last)
    (resp : Fin (2^b) → K) (same : ∀ j : Fin (2^b), j.val ∈ unique a w n → expected c a j = resp j)
    (size : n ≤ 106) (long : 728 < (queryInput a.seed a.nonce n).length) :
    Connects step start q c w ⟨c.src a.word,initial⟩ (nextNode c w a last resp gamma) := by
  obtain ⟨seed,len,pow,_,_⟩ := WhirProofRounds.drawn run.drawOk
  rw [run.seed] at len pow
  refine ⟨a,last,⟨tr,head,seed.symm.trans run.seed⟩,long,rfl,rfl,run.sums,folded,?_⟩
  intro i near
  let dst := c.dst a.pre a.view
  let base := put last (row dst i)
  refine ⟨constraints c.w a w n d resp base,gamma,?_,?_,rfl,rfl⟩
  · exact ⟨run.ready,run.point,run.covered,run.draws,
      linked c.w a w n resp base run.sums.1 ⟨len,pow⟩ same⟩
  · refine ⟨out.post.input,_,view,extend head (WhirShiftBytes.queries b n run.drawOk).1,
      run.before,?_,run.done,Nat.succ_le_succ size⟩
    refine (run.reader i near).trans ?_
    have eq : (fun j => expected c a (drawn a w n j)) = fun j => resp (drawn a w n j) :=
      funext fun j => same _ ((WhirOpeningRows.sampled a w n _).mpr ⟨j,rfl⟩)
    unfold constraints
    rw [eq]

end
end

section
open WhirVeilWire (blocks message count cap Proof points payload codec pair label)
open WhirMainStages (tailOf tailCodec tailTag opening)
open WhirStageWire (frame vec ext size frame_length)
open WhirStageReader (Spec Message pre lengthAt)
open WhirRowReplay (extension stride)
open WhirSharedSumcheck (gammaTag)
open WhirSharedMachine (shared history)
open WhirMultiProof (Quartic extValue)
open WhirVeilBatch (Verify tag)
open WhirAuxLinear (poly)
open WhirGoldFour (K)
open WhirPriorScalars (rate)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory
noncomputable section
variable (pr : Digest) {p r : ℕ} (spec : Spec p r) (msg : Message spec)
variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
open WhirVeilFirst (Trace nextNode expected)
open WhirMainInner (Readers schedule node initial corrected)
open WhirVeilWire (response cell index)
open WhirOodBinding (Ticket)
open WhirProofRounds (Queries)
open WhirSharedSumcheck (State)
open WhirPriorScalars (View)
open WhirFoldTransfer (layout)
variable {g : ℕ} (grind : g = 17 ∨ g = 18) (cfg : Readers S R q) {w : World}
open WhirVeilOffsets (Sound suffix)
theorem first {fuel : ℕ} (head : msg.out.second.1.head? = some 0)
    (sound : Sound pr spec step start q w)
    (draws : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    {otp : Quartic} {tail : Fin 228 → Quartic} (bytes : msg.suffix = suffix otp tail)
    (ticket : Ticket cfg.first.r 19 1)
    (long : 728 < (queryInput ticket.seed ticket.nonce 106).length)
    (word : ticket.word = fun i j => corrected (opening spec msg pr) (layout 19 1 (i,j)))
    {last : State K} {gamma : K} {tr : Transcript} {out : Queries}
    {shift : Input} {view : View cfg.first.r}
    (run : Trace step start (schedule pr grind cfg).first w ticket (initial (opening spec msg pr)) last gamma tr out shift view)
    (folded : Folded step start q (schedule pr grind cfg).first w ticket
      (initial (opening spec msg pr)) last)
    (post : Input) (raw : Fin (blocks out.post.input).length → Fin 2 → K)
    (y : Proof out.post.input) (quot : Fin 227 → Quartic) (z : K)
    (auth : ∀ i j, raw i j = (opening spec msg pr).row.1 (cell out.post.input (index out.post.input i j)))
    (prior : msg.out.second.1 <+: tr.input)
    (done : WhirGamma.completed pr WhirVeilBatch.tag
      (out.post.input ++ shift ++ message out.post.input y quot) post z
      (shared w) (history step q start w).2)
    (ok : WhirVeilBatch.Verify (poly (opening spec msg pr).tail) (poly (fun i => extValue (quot i)))
      (points out.post.input) (fun i => extValue (y i)) z) :
    Connects step start q (schedule pr grind cfg).first w (node pr grind cfg (opening spec msg pr))
      (nextNode (schedule pr grind cfg).first w ticket last
        (response out.post.input raw y (WhirMainInner.generator 20) ticket.alpha) gamma) := by
  have early := prior.trans (WhirShiftBytes.queries 19 106 run.drawOk).1
  have good := sound msg fuel otp tail _ shift post y quot gamma z draws bytes early run.done done ok
  have root : node pr grind cfg (opening spec msg pr) =
      ⟨(schedule pr grind cfg).first.src ticket.word,initial (opening spec msg pr)⟩ := by rw [word]; rfl
  rw [root]
  refine connects step start (schedule pr grind cfg).first w ticket (extend head prior) run folded
    (response out.post.input raw y (WhirMainInner.generator 20) ticket.alpha) ?_ (by decide) long
  intro j mem
  have sampled := WhirVeilWire.sampled run.drawOk
  rw [run.seed] at sampled
  unfold expected
  rw [word]
  exact WhirVeilWire.agrees _ raw y _ ticket.alpha (opening spec msg pr) auth good j (by rw [sampled]; exact mem)

end
end

section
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
open WhirMainFold (Edge)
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
variable (pr : Digest) (grind : g = 17 ∨ g = 18) (cfg : Readers S R q)
    (spec : Spec p r) (msg : Message spec)
open WhirMainPath (First)
theorem beginRound {dst : Node 17} {after : Input} {root : Digest}
    (good : w ∉ WhirTotalView.bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32) (safe : ¬ Collision (cache step start q w))
    (sound : WhirVeilOffsets.Sound pr spec step start q w)
    (draws : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (head : msg.out.second.1.head? = some 0)
    (run : First step start w ctx fuel pr grind cfg spec msg dst after root) :
    Connects step start q (schedule pr grind cfg).first w
      (node pr grind cfg (opening spec msg pr)) dst ∧ after.head? = some 0 := by
  obtain ⟨st,out,otp,tail,num,groups,cols,tree,y,quot,z,bytes,valid,rows,init,check,eq,_⟩ := run
  let c := (schedule pr grind cfg).first
  let v := opening spec msg pr
  let word := fun i j => corrected v (layout 19 1 (i,j))
  let key := out.reply.queries.post.input
  have accepted := WhirMainTickets.valid step start 0 w fuel c _ _ _ _ _ good timely (Or.inl rfl) valid
  have replay := WhirHonestScalarSegment.block step start c w 0 fuel (initial v) msg.out.second.1
    st out word head good rfl accepted
  obtain ⟨tr,shift,sub,postEq,h⟩ := trace step start c w 0 fuel (initial v) msg.out.second.1
    st out word good rfl accepted
  obtain ⟨opened,done,test⟩ := WhirMainChecks.accepted step start w pr fuel groups cols
    ctx tree key out.reply.post v.tail y quot check
  rw [postEq] at done
  have auth := WhirMainColumns.authenticated groups cols _ ctx tree key pr spec msg safe opened rows init
  rw [eq]
  have front := extend (extend head sub) (WhirShiftBytes.queries 19 106 h.drawOk).1
  refine ⟨?_,extend (extend (extend front (List.prefix_append _ _))
    (List.prefix_append _ _)) (WhirGateLoop.receipt done).2⟩
  have long := WhirProbeLength.round (WhirProbeLength.initial pr spec)
    (WhirMainLocator.start pr spec msg draws bytes) good valid.passed
  exact first pr spec msg step start q grind cfg head sound draws bytes
    (chosen c w 0 msg.out.second.1 st out word) long rfl h replay after
    (combined groups cols key msg.out.fold.xs) y quot z auth sub done test

end
end

section
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history)
open WhirForkExecution (Check Passed next split)
open WhirProofProgram (ensure ensured)
open WhirJointQueries (Nonce seedPhase positions Log)
open WhirMultiProof (Quartic extValue extWord Cache Safe array ext_final ext_binding)
open WhirCosetEvaluation (inverses domain powEval)
open WhirCosetFold (fold)
open WhirProofRounds (Opening Queries draw drawn values authenticate auth)
open WhirSharedSumcheck (State)
open WhirOodBinding (Node Ticket Config BlockTrace put)
open WhirFoldTransfer (Attempt covered Draws vertices)
open WhirGateWire (scalar)
open WhirMerkleCache (cache)
open WhirVeilFirst (Trace nextNode connects expected)
open WhirPriorScalars (View)
noncomputable section
variable {S R : Type} {g q b k d n : ℕ} (step : S → OracleMachine.Command S R)
    (start : S) (u : World)
open WhirMainOpenings (attempt Final finish commit compared accumulated target answer)
open WhirMultiProof (Collision frozen word)
open WhirDigestReads (Same)
variable (ctx : Digest) (round : ℕ) (sample final : Cache) (root : Digest)
open WhirMainHits (Hits selfSafe)
theorem finishRound (c : Config 12 3 6 39 g)
    (pick : Fin (q+1) → Log (S ⊕ R) → Attempt 12 3)
    (src : Node 9) (e : State K) (tr : Transcript) (p : Final)
    (ctx root : Digest) (old : Cache) (alpha : Fin 3 → K)
    (head : tr.input.head? = some 0)
    (clean : ¬ Collision (cache step start q u))
    (hit : let t := attempt u tr p ctx root old alpha
           Hits ctx 3 old (cache step start q u) root 12 3
             (positions t.seed t.nonce 12 39 u).mergeSort.dedup)
    (eq : src.root = c.src (extWord ctx 3 old root 12 3))
    (loop : BlockTrace step start q c.profile c.plan c.states c.msg u
      (c.src (extWord ctx 3 old root 12 3)) alpha src.state e)
    (replay : WhirHonestScalarLoop.Block c.profile (WhirHonestScalarSegment.terminalReader c) u
      (history step q start u).2 (c.src (extWord ctx 3 old root 12 3)) c.w
      (extWord ctx 3 old root 12 3) alpha src.state e)
    (samples : Draws c.profile c.plan c.read u (history step q start u).2 3
      (vertices (inverses c.w 3) (extWord ctx 3 old root 12 3)) alpha)
    (cover : covered step start q pick 39 (attempt u tr p ctx root old alpha) u)
    (ok : Passed u (history step q start u).2 (finish tr p ctx root g c.w alpha e.weight e.sigma) ()) :
    Ends step start q pick c u src := by
  obtain ⟨a,drawOk,rest⟩ := split ok
  obtain ⟨_,authOk,rest⟩ := split rest
  obtain ⟨_,points,dot⟩ := split rest
  obtain ⟨seed,len,pow,order,_⟩ := drawn drawOk
  let ticket := attempt u tr p ctx root old alpha
  have js : (positions ticket.seed ticket.nonce 12 39 u).mergeSort.dedup = a.unique := by
    change (positions (seedPhase (commit p tr) u).run.1 p.nonce 12 39 u).mergeSort.dedup = _
    rw [← seed,← order]
    rfl
  have seedEq : ticket.seed = a.seed := seed.symm
  refine ⟨ticket,e,⟨commit p tr,extend head (List.prefix_append _ _),rfl⟩,
    WhirProbeLength.final u tr p,eq,loop,replay,cover,samples,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · rw [seedEq]; exact len
    · rw [seedEq]; exact pow
    intro j hj
    have mem : j ∈ a.unique := by rw [← js]; exact hj
    obtain ⟨i,rfl,eq'⟩ := compared points j mem
    refine ⟨i,rfl,?_⟩
    have wordEq : ticket.word = extWord ctx 3 old root 12 3 := rfl
    rw [wordEq,hit i hj,ext_binding (selfSafe _ _ clean) (auth step start q u authOk) i mem,
      show ticket.alpha = alpha from rfl,eq',WhirCosetEvaluation.pow_eval]
    rfl
  · have checked := (ensured u dot).1
    rw [accumulated] at checked
    change WhirSharedSumcheck.dot e.size (target p) e.weight = e.sigma
    rw [loop.1]
    exact checked
end

end
end FormalProof4FHE.HasteBoots.WhirHonestMainChain
