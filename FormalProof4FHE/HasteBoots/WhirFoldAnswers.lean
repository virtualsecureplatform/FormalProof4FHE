module
public import FormalProof4FHE.HasteBoots.WhirShiftMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFoldAnswers
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirForkExecution (Passed Check split returned)
open WhirGoldFour (K)
open WhirProofLoop (Word Stage Output roundProgram indexAt indexed challenges responseAt startResponse)
open WhirProofRounds (Message Reply exchange Opening authenticate)
open WhirOodBinding (Config Edge Auxiliary)
open WhirPriorScalars (View back)
open WhirSharedSumcheck (State)
open WhirSharedMachine (history)
open WhirBlockAccess (Layout)
open WhirTotalView (bad ready view prefix_view)
open WhirMultiProof (Cache Collision Safe extWord extValue)
open WhirMerkleCache (cache)
open WhirSharedPath (Instance sourceWord)
open WhirCosetEvaluation (inverses)
open WhirCosetFold (fold)
noncomputable section

variable {S R : Type} {q g b k d t : ℕ} {u : World} {log : List Observation}
    (round fuel : ℕ) (edge : Edge S R q b k d t g)
    {s : State K} {pre : Input} {stage : Stage k} {out : Output k}
    {opening : List ℕ → Check Unit}

def folded (omega : K) (word : Word b k) (alpha : Fin k → K) (i : Fin (2^b)) :=
  fold (inverses omega k i) k (word i) alpha

def answers (a : Layout round edge.toConfig) (xs : Input) (v : View edge.r) :=
  let seed := a.init (xs.take a.offset) (back edge.profile edge.plan a.offset v)
  folded edge.w seed.1 (fun i => v (a.idx i))

theorem decoded (a : Layout round edge.toConfig) {word : Word b k}
    (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) out)
    (good : u ∉ bad) (len : a.offset = pre.length)
    (init : a.init pre (view edge.profile pre edge.plan u) = (word,s)) :
    answers round edge a out.reply.queries.post.input (WhirViewMachine.queryView u edge out) =
      folded edge.w word (challenges out.trace) := by
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨reply,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have top := (List.prefix_append _ _).trans (WhirBlockAccess.point_prefix round fuel he)
  have sub := (WhirAlphaPlan.reads edge.profile round fuel hx).1.trans top
  let key := reply.queries.post.input
  have proj : WhirPriorScalars.Ready edge.profile key
      (WhirAlphaPlan.plan edge.profile round k 0 pre.length) u
      (fun i => view edge.profile key edge.plan u (a.idx i)) := by
    intro i
    rw [← len,← a.slots i]
    exact ready _ _ _ _ good _
  have alpha := WhirBlockAccess.unique proj (WhirAlphaPlan.ready edge.profile round fuel hx top)
  change answers round edge a key (view edge.profile key edge.plan u) = folded _ _ (challenges xs)
  unfold answers
  rw [len,← List.prefix_iff_eq_take.mp sub,prefix_view _ _ _ _ sub good,init,alpha]

theorem opened (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) out) :
    Passed u log (opening out.reply.queries.unique) () ∧
      ∀ i, (indexAt b t out.reply.queries.ordered i).val ∈ out.reply.queries.unique := by
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨reply,he,rest⟩ := split rest
  obtain ⟨⟨⟩,auth,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨_,_,rest⟩ := split he
  obtain ⟨queries,hq,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have order := (WhirProofRounds.drawn hq).2.2.2.1
  rw [WhirJointQueries.positions_eq] at order
  refine ⟨auth,fun i => ?_⟩
  change (indexAt b t queries.ordered i).val ∈ queries.unique
  rw [WhirProofRounds.Queries.unique,order,indexed,List.mem_dedup,List.mem_mergeSort]
  exact List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

variable (step : S → OracleMachine.Command S R) (start : S)

theorem middle {ctx root : Digest} (op : Opening k)
    (clean : ¬ Collision (cache step start q u))
    (ok : Passed u (history step q start u).2
      (roundProgram round fuel q edge s pre stage
        (fun js => authenticate ctx root round b js op)) out) (i : Fin t) :
    let pos := indexAt b t out.reply.queries.ordered i
    folded edge.w (extWord ctx round (cache step start q u) root b k) (challenges out.trace) pos =
      responseAt q edge out op pos := by
  obtain ⟨auth,hit⟩ := opened round fuel edge ok
  have safe : Safe (cache step start q u) (cache step start q u) root b :=
    ⟨clean,by rintro ⟨x,y,_,h,no⟩; exact no h⟩
  have verified := WhirProofRounds.auth step start q u auth
  intro pos
  rw [folded,WhirMultiProof.ext_binding safe verified pos (hit i)]
  rfl

theorem first (aux : Auxiliary S R q g) (inst : Instance) (old : Cache) (eta : K)
    (op : WhirProofProgram.Base) (tab : WhirGroupSlots.Table) {st : Stage 2} {x : Output 2}
    (held : WhirCacheAgreement.All inst.commitments old (cache step start q u))
    (mask : WhirAuxMask.Opens old (cache step start q u) inst.maskRoot)
    (setup : Passed u (history step q start u).2
      (WhirProofProgram.prepare inst.groups inst.commitments op.paths.length) tab)
    (ok : Passed u (history step q start u).2
      (roundProgram 0 fuel q aux.first s pre st
        (fun js => WhirProofProgram.base inst.groups inst.commitments inst.maskRoot tab js op)) x)
    (i : Fin 106) :
    let pos := indexAt 15 106 x.reply.queries.ordered i
    folded aux.first.w (sourceWord inst old eta) (challenges x.trace) pos =
      startResponse q aux eta op x pos := by
  obtain ⟨auth,hit⟩ := opened 0 fuel aux.first ok
  have verified := WhirProofProgram.base_ok step start q u setup auth
  intro pos
  exact WhirOpeningRows.mix_eq _ _ _ _ _ pos (extValue inst.maskClaim) held mask verified (hit i)
end
end FormalProof4FHE.HasteBoots.WhirFoldAnswers
