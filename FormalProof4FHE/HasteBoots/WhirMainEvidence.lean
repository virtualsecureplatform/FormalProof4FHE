module
public import FormalProof4FHE.HasteBoots.WhirMainOpenings
public import FormalProof4FHE.HasteBoots.WhirMainColumns

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainEvidence
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirStageReader (Message Spec)
open WhirSharedMachine (history shared)
open WhirForkExecution (Passed)
open WhirMultiProof (Quartic extValue extWord Cache)
open WhirCosetEvaluation (inverses)
open WhirProofRounds (Opening Queries values authenticate)
open WhirSharedSumcheck (State)
open WhirOodBinding (Node Ticket BlockTrace)
open WhirFoldTransfer (covered Draws vertices layout)
open WhirVeilFirst (Trace nextNode)
open WhirMainInner (Readers schedule node initial corrected generator)
open WhirMainStages (opening)
open WhirVeilWire (blocks response points message Proof)
open WhirVeilOffsets (suffix Sound)
open WhirMainOpenings (answer attempt Final finish)
open WhirOpeningRows (Execution unique destination extValueAt)
open WhirPriorScalars (View)
open WhirAuthenticatedChain (Slot All snapshot)
open WhirAuxLinear (poly)
noncomputable section

variable {S R : Type} {g q p r : ℕ} (step : S → OracleMachine.Command S R)
    (start : S) (w : World) (slots : Fin 6 → Slot S R) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (cfg : Readers S R q) (spec : Spec p r) (msg : Message spec)

/-- The tail and the authenticated first response. -/
def First (dst : Node 17) :=
  let c := (schedule pr grind cfg).first
  let v := opening spec msg pr
  ∃ (otp : Quartic) (tail : Fin 228 → Quartic) (a : Ticket cfg.first.r 19 1)
    (e : State K) (gamma : K) (tr : Transcript) (out : Queries) (shift : Input)
    (view : View cfg.first.r) (post : Input)
    (raw : Fin (blocks out.post.input).length → Fin 2 → K)
    (y : Proof out.post.input) (quot : Fin 227 → Quartic) (z : K),
    msg.suffix = suffix otp tail ∧
    a.word = (fun i j => corrected v (layout 19 1 (i,j))) ∧
    Trace step start c w a (initial v) e gamma tr out shift view ∧
    WhirMainColumns.Supplied (WhirMerkleCache.cache step start q w) out.post.input pr spec msg raw ∧
    msg.out.second.1 <+: tr.input ∧
    WhirGamma.completed pr WhirVeilBatch.tag
      (out.post.input ++ shift ++ message out.post.input y quot) post z
      (shared w) (history step q start w).2 ∧
    WhirVeilBatch.Verify (poly v.tail) (poly (fun i => extValue (quot i)))
      (points out.post.input) (fun i => extValue (y i)) z ∧
    dst = nextNode c w a e (response out.post.input raw y (generator 20) a.alpha) gamma

def Second (src : Node 17) (dst : Node 13) :=
  let c := (schedule pr grind cfg).second
  ∃ (ctx root : Digest) (old : Cache) (i : Fin 6) (a : Ticket cfg.second.r 15 4)
    (e : State K) (gamma : K) (tr : Transcript) (out : Queries) (shift : Input)
    (view : View cfg.second.r) (op : Opening 4),
    snapshot step start q (slots i) w = ⟨ctx,root,old,15⟩ ∧
    a.word = extWord ctx 1 old root 15 4 ∧
    src.root = c.src a.word ∧
    Trace step start c w a src.state e gamma tr out shift view ∧
    Passed w (history step q start w).2 (authenticate ctx root 1 15 out.unique op) () ∧
    dst = nextNode c w a e (answer c.w a.alpha op out) gamma

def Third (src : Node 13) (dst : Node 9) :=
  let c := (schedule pr grind cfg).third
  ∃ (ctx root : Digest) (old : Cache) (i : Fin 6) (a : Ticket cfg.third.r 13 4)
    (e : State K) (gamma : K) (op : Opening 4),
    snapshot step start q (slots i) w = ⟨ctx,root,old,13⟩ ∧
    a.word = extWord ctx 2 old root 13 4 ∧
    src.root = c.src a.word ∧
    Passed w (history step q start w).2 (authenticate ctx root 2 13 (unique a w 59) op) () ∧
    Execution w 59 step start c a src.state e
      (extValueAt 59 c a (values op (unique a w 59))) gamma ∧
    dst = destination w 59 c a e (extValueAt 59 c a (values op (unique a w 59))) gamma

def Last (src : Node 9) :=
  let c := (schedule pr grind cfg).last
  ∃ (ctx root : Digest) (old : Cache) (i : Fin 6) (e : State K)
    (tr : Transcript) (proof : Final) (alpha : Fin 3 → K),
    snapshot step start q (slots i) w = ⟨ctx,root,old,12⟩ ∧
    src.root = c.src (extWord ctx 3 old root 12 3) ∧
    BlockTrace step start q c.profile c.plan c.states c.msg w
      (c.src (extWord ctx 3 old root 12 3)) alpha src.state e ∧
    Draws c.profile c.plan c.read w (history step q start w).2 3
      (vertices (inverses c.w 3) (extWord ctx 3 old root 12 3)) alpha ∧
    covered step start q cfg.pick 39 (attempt w tr proof ctx root old alpha) w ∧
    Passed w (history step q start w).2 (finish tr proof ctx root g c.w alpha e.weight e.sigma) ()

def Checks :=
  ∃ x y z, First step start w pr grind cfg spec msg x ∧
    Second step start w slots pr grind cfg x y ∧
    Third step start w slots pr grind cfg y z ∧
    Last step start w slots pr grind cfg z

theorem chain {fuel : ℕ}
    (all : All step start q slots w)
    (uniqueCache : ¬ WhirMultiProof.Collision (WhirMerkleCache.cache step start q w))
    (sound : Sound pr spec step start q w)
    (draws : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (checks : Checks step start w slots pr grind cfg spec msg) :
    WhirMainFold.Chain step start q (schedule pr grind cfg) w
      (node pr grind cfg (opening spec msg pr)) := by
  obtain ⟨x,y,z,one,two,three,four⟩ := checks
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · obtain ⟨otp,tail,a,e,gamma,tr,out,shift,v,post,raw,t,quot,point,
      bytes,word,run,auth,sub,done,ok,eq⟩ := one
    rw [eq]
    exact WhirVeilOffsets.first pr spec msg step start q grind cfg sound draws bytes a word
      run post raw t quot point (WhirMainColumns.cells _ _ uniqueCache auth) sub done ok
  · obtain ⟨ctx,root,old,i,a,e,gamma,tr,out,shift,v,op,mark,word,src,run,ok,eq⟩ := two
    have safe := WhirMainOpenings.safe step start w slots all mark ok
    have h := WhirMainOpenings.middle step start w (schedule pr grind cfg).second a run op
      word safe ok (by decide)
    rw [← src] at h
    rw [eq]
    exact h
  · obtain ⟨ctx,root,old,i,a,e,gamma,op,mark,word,src,ok,run,eq⟩ := three
    have h := WhirMainOpenings.third step start w slots (schedule pr grind cfg).third
      a y.state e gamma op all mark word ok run
    rw [← src] at h
    rw [eq]
    exact h
  · obtain ⟨ctx,root,old,i,e,tr,proof,alpha,mark,eq,loop,samples,cover,ok⟩ := four
    have safe := WhirMainOpenings.final_safe step start w slots all mark ok
    exact WhirMainOpenings.last step start w (schedule pr grind cfg).last cfg.pick z e tr proof
      ctx root old alpha safe eq loop samples cover ok

end
end FormalProof4FHE.HasteBoots.WhirMainEvidence
