module
public import FormalProof4FHE.HasteBoots.WhirCausalAlpha

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalGamma
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofLoop (Word Stage Output roundProgram challenges shift post indexAt)
open WhirForkExecution (Passed Check split returned)
open WhirSharedSumcheck (State Shift gammaTag)
open WhirKeyCache (Decoded decode Selectors Stable)
open WhirCandidateLedger (Slot)
open WhirPriorScalars (Ready rate Request View back)
open WhirCausalBack (Gammas)
open WhirCausalAlpha (Start Fits geometry plan)
open WhirOodBinding (Config Edge Root row put)
open WhirSharedMachine (history shared)
open WhirNonceLocator (Locator Correct)
open WhirTotalView (view ready)
open WhirDynamicPlan (config installed layout slot)
open WhirRowSearch (streamKey)
open WhirAuxLinear (trap)
open WhirMerkleCache (cache)
open scoped Classical
noncomputable section

variable {S R : Type} {b k d t g N r fuel q : ℕ} (pr ctx : Digest) (sel : Selectors)
    (step : S → OracleMachine.Command S R) (start : S)
    (round : ℕ) (loc : Locator N) (p : Start b k)

def read (cfg : Config b k d t g) (xs : Input) (a : Decoded) (v : View (N*(k+1)+p.n)) :=
  let i := loc.locate xs
  let c := config pr round loc (p.atKey a) (geometry cfg)
  let l := layout pr round loc (p.atKey a) (geometry cfg) i
  let seed := l.init (xs.take l.offset) (back pr c.plan l.offset v)
  let answer := WhirFoldAnswers.folded cfg.w seed.1 (fun j => v (l.idx j))
  WhirShiftBytes.reconstruct round b t c l (slot (p.atKey a) i 0) xs v answer

variable (edge : Edge S R q b k d t g) {u : World} {log : List Observation}
    {s : State K} {pre : Input} {word : Word b k} {stage : Stage k}
    {o : Output k} {opening : List ℕ → Check Unit} {response : Fin (2^b) → K}

theorem reconstruct (good : u ∉ WhirTotalView.bad)
    (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) o)
    (pos : Correct loc pre) (a : Decoded)
    (init : p.get a pre (view edge.profile pre p.prior u) = (word,s))
    (auth : WhirCausalPull.Matches edge.w o word response) :
    let xs := o.reply.queries.post.input
    read edge.profile round loc p edge.toConfig xs a
      (view edge.profile xs (plan edge.profile round loc p) u) =
      shift q edge s stage o response := by
  have mem := (WhirFoldAnswers.opened round fuel edge ok).2
  obtain ⟨i,len,choose⟩ := pos
  let block := p.atKey a
  let cc := config edge.profile round loc block (geometry edge.toConfig)
  let l := layout edge.profile round loc block (geometry edge.toConfig) i
  have installedAt := installed edge.profile round loc block (geometry edge.toConfig)
    u s pre word i len choose init
  have seed : l.init pre (view edge.profile pre cc.plan u) = (word,s) :=
    installedAt.2.2.2.2.1
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨reply,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  let key := reply.queries.post.input
  have top := (List.prefix_append _ _).trans (WhirBlockAccess.point_prefix round fuel he)
  have sub := (WhirAlphaPlan.reads edge.profile round fuel hx).1.trans top
  have proj : Ready edge.profile key
      (WhirAlphaPlan.plan edge.profile round k 0 pre.length) u
      (fun j => view edge.profile key cc.plan u (l.idx j)) := by
    intro j
    have slotEq : cc.plan (l.idx j) =
        WhirAlphaPlan.plan edge.profile round k 0 l.offset j := l.slots j
    rw [← (show l.offset = pre.length from len),← slotEq]
    exact ready _ _ _ _ good _
  have alpha := WhirBlockAccess.unique proj (WhirAlphaPlan.ready edge.profile round fuel hx top)
  have atPoint : cc.plan (slot block i 0) =
      ⟨WhirOodBinding.pointTag,(WhirProofRounds.key round stage.msg (post k xs pre)).length⟩ := by
    change WhirDynamicPlan.requests edge.profile round loc block (slot block i 0) = _
    have sz := WhirSchedule.length edge.profile round (fuel := fuel) (msg := stage.checks)
      (j := 0) (sigma := s.sigma) (w := u) (log := log) (pre := pre) (out := xs) hx
    simp only [WhirDynamicPlan.point,WhirProofRounds.key,List.length_append,
      TranscriptFrame.encode_length,List.length_ofFn,sz,WhirSchedule.position,len]
  let v := view edge.profile key cc.plan u
  let answer := WhirFoldAnswers.folded edge.w
    (l.init (key.take l.offset) (back edge.profile cc.plan l.offset v)).1
    (fun j => v (l.idx j))
  have eq : answer = WhirFoldAnswers.folded edge.w word (challenges xs) := by
    have small : back edge.profile cc.plan pre.length v = view edge.profile pre cc.plan u :=
      WhirTotalView.prefix_view _ _ _ _ sub good
    unfold answer
    rw [show l.offset = pre.length from len,← List.prefix_iff_eq_take.mp sub,small,seed]
    exact congrArg (WhirFoldAnswers.folded edge.w word) alpha
  intro key'
  unfold read
  rw [choose key' sub]
  apply WhirShiftBytes.reconstructed round b t cc l (slot block i 0) good len seed atPoint
    hx he answer response
  intro j
  rw [eq]
  exact auth _ (mem j)

theorem before (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) o) :
    pre <+: o.reply.queries.post.input := by
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨_,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  exact (WhirAlphaPlan.reads edge.profile round fuel hx).1.trans
    ((List.prefix_append _ _).trans (WhirBlockAccess.point_prefix round fuel he))

def failure (i : Slot) (dst : Root d) (c : Shift) (x : K) :=
  c.count ≤ 107 ∧ trap ({ c with base := put c.base (row dst i) } : Shift).gaps x

theorem small (i : Slot) (dst : Root d) (c : Shift) :
    (Finset.univ.filter (failure i dst c)).card ≤ 107 := by
  by_cases h : c.count ≤ 107
  · unfold failure
    simp only [h,true_and]
    exact (WhirAuxLinear.count _).trans h
  · unfold failure
    simp [h]

theorem charge (nextRoot : Decoded → Root d) (limit : t+1 ≤ 107) :
    ∃ e : Set World, law e ≤ (2^36 : ENNReal) * rate q 107 ∧
      ∀ w ∉ e, Stable step start q edge.profile ctx sel w → w ∉ WhirTotalView.bad →
      ∀ {fuel s pre stage opening out word response dst},
        Passed w (history step q start w).2 (roundProgram round fuel q edge s pre stage opening) out →
        Correct loc pre → Fits edge.profile ctx sel step start q p w pre word s →
        WhirCausalPull.Matches edge.w out word response →
        (∀ x : Input, out.reply.queries.post.input <+: x →
          nextRoot (decode edge.profile ctx sel x (cache step start q w)) = dst) →
        Gammas edge.toConfig dst stage out response s := by
  let fail := fun i xs a v => failure i (nextRoot a) (read edge.profile round loc p edge.toConfig xs a v)
  obtain ⟨e,sz,he⟩ := WhirOodBinding.slots _ (rate q 107) (fun i =>
    WhirKeyCache.charge step start q edge.profile ctx sel gammaTag (plan edge.profile round loc p)
      (fail i) 107 (fun _ _ _ => small ..))
  refine ⟨e,sz,?_⟩
  intro w outside stable good fuel s pre stage opening out word response dst
    ok pos fits auth found i _ bad
  let key := out.reply.queries.post.input
  let x := streamKey edge.profile gammaTag key
  have sub : key <+: x := by
    unfold x
    rw [WhirAuxFork.prefix_key]
    exact List.prefix_append _ _
  have no := he w outside i stable _ _ _ (WhirCarry.draw ok) _
    (ready edge.profile key (plan edge.profile round loc p) w good)
  have init := fits x ((before round edge ok).trans sub)
  have eq := reconstruct round loc p edge good ok pos _ init auth
  unfold fail at no
  rw [found x sub,eq] at no
  exact no ⟨limit,bad⟩

variable {M B J : ℕ} (nextLoc : Locator M)

def carryPlan (prior : Fin r → Request) : Fin (M+r) → Request :=
  Fin.append (fun i => ⟨gammaTag,nextLoc.offset i - WhirRowReplay.stride pr gammaTag⟩) prior

def carry (cfg : Config b k d t g) (nextWord : Decoded → Word B J) : Start B J :=
  let prior := plan pr round loc p
  ⟨_,carryPlan pr nextLoc prior,fun a xs v =>
    let i := nextLoc.locate xs
    let l := nextLoc.offset i - WhirRowReplay.stride pr gammaTag
    let values := back pr prior l (fun j => v (Fin.natAdd M j))
    (nextWord a,(read pr round loc p cfg (xs.take l) a values).next (v (i.castAdd _)))⟩

theorem move (prior : Fin r → Request) (good : u ∉ WhirTotalView.bad)
    {postKey : Input} {x : K} (atEnd : Correct nextLoc postKey)
    (done : WhirGamma.completed pr gammaTag pre postKey x (shared u) log) :
    let i := nextLoc.locate postKey
    let v := view pr postKey (carryPlan pr nextLoc prior) u
    nextLoc.offset i - WhirRowReplay.stride pr gammaTag = pre.length ∧
      postKey.take pre.length = pre ∧
      back pr prior pre.length (fun j => v (Fin.natAdd M j)) = view pr pre prior u ∧
      v (i.castAdd r) = x := by
  obtain ⟨i,len,choose⟩ := atEnd
  obtain ⟨sz,sub⟩ := WhirGateLoop.receipt done
  have eq : nextLoc.offset i - WhirRowReplay.stride pr gammaTag = pre.length := by
    rw [len,sz,Nat.add_sub_cancel]
  intro j v
  have proj : (fun h => v (Fin.natAdd M h)) = view pr postKey prior u := by
    funext h
    have slotEq : carryPlan pr nextLoc prior (Fin.natAdd M h) = prior h := by
      simp only [carryPlan,Fin.append_right]
    exact congrArg (fun r => view pr postKey (fun _ : Fin 1 => r) u 0) slotEq
  have idx : j = i := choose _ (List.prefix_refl _)
  rw [idx,proj]
  refine ⟨eq,(List.prefix_iff_eq_take.mp sub).symm,WhirTotalView.prefix_view _ _ _ _ sub good,?_⟩
  let one : Fin 1 → Request := fun _ => ⟨gammaTag,pre.length⟩
  have real : Ready pr postKey one u (fun _ => x) :=
    fun _ => WhirGatePlan.from_record _ (WhirGateLoop.record done rfl (List.prefix_refl _))
  have same := WhirBlockAccess.unique (ready pr postKey one u good) real
  have slotEq : carryPlan pr nextLoc prior (i.castAdd r) = one 0 := by
    simp only [carryPlan,Fin.append_left,eq,one]
  exact (congrArg (fun r => view pr postKey (fun _ : Fin 1 => r) u 0) slotEq).trans (congrFun same 0)

theorem advance (nextWord : Decoded → Word B J) {dst : Word B J}
    (good : u ∉ WhirTotalView.bad)
    (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) o)
    (pos : Correct loc pre) (atEnd : Correct nextLoc o.reply.post)
    (fits : Fits edge.profile ctx sel step start q p u pre word s)
    (auth : WhirCausalPull.Matches edge.w o word response)
    (found : ∀ x : Input, o.reply.queries.post.input <+: x →
      nextWord (decode edge.profile ctx sel x (cache step start q u)) = dst) :
    Fits edge.profile ctx sel step start q
      (carry edge.profile round loc p nextLoc edge.toConfig nextWord)
      u o.reply.post dst ((shift q edge s stage o response).next o.reply.gamma) := by
  intro x sub
  have done := WhirCarry.draw ok
  have lower := (WhirGateLoop.receipt done).2.trans sub
  have init := fits x ((before round edge ok).trans lower)
  have eq := reconstruct round loc p edge good ok pos _ init auth
  obtain ⟨sz,take,prior,draw⟩ := move edge.profile nextLoc
    (plan edge.profile round loc p) good atEnd done
  simp only [carry,sz,take,prior,draw,eq,found x lower]

end
end FormalProof4FHE.HasteBoots.WhirCausalGamma
