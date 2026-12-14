module
public import FormalProof4FHE.HasteBoots.WhirCausalOod
public import FormalProof4FHE.HasteBoots.WhirRepresentative

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalTrace
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirForkVerifier (Wire Output stage inst)
open WhirForkPath (Public)
open WhirForkExecution (Passed Check split returned next)
open WhirAuxFork (Parent)
open WhirMultiProof (Cache Collision extWord)
open WhirNonceLocator (Locator Correct constant)
open WhirDynamicSchedule (loc1 loc2)
open WhirRepresentative (Geometry step setup empty run program final Reached)
open WhirContinuation (Trace)
open WhirSharedMachine (history)
open WhirKeyCache (Selectors Decoded decode)
open WhirProofLoop (after roundProgram)
open WhirNonceOffsets (initial)
open WhirRootReader (digest)
open WhirSharedPath (sourceWord)
noncomputable section

variable {S R : Type} {N j b d t g n m k : ℕ} (pr : Digest)

def point (z : Locator N) (round width : ℕ) (x : Input) :=
  digest (x.take (WhirSchedule.position pr round width (z.offset (z.locate x))))

theorem point_at (z : Locator N) (round : ℕ)
    {q fuel : ℕ} {edge : WhirOodBinding.Edge S R q b j d t g}
    {s : WhirSharedSumcheck.State WhirGoldFour.K} {pre : Input}
    {p : WhirProofLoop.Stage j} {o : WhirProofLoop.Output j} {opening : List ℕ → Check Unit}
    {w : World} {log : List Observation}
    (ok : Passed w log (roundProgram round fuel q edge s pre p opening) o)
    (loc : Correct z pre) :
    ∀ x : Input, WhirProofRounds.key round p.msg (after pre o) <+: x →
      point edge.profile z round j x = p.msg.nextRoot := by
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨i,len,sel⟩ := loc
  intro x sub
  have pref := (WhirAlphaPlan.reads edge.profile round fuel hx).1
  have hit := sel x (pref.trans ((List.prefix_append _ _).trans sub))
  have size := WhirSchedule.length edge.profile round hx
  have eq : (WhirProofRounds.key round p.msg (WhirProofLoop.post j xs pre)).length =
      WhirSchedule.position edge.profile round j pre.length := by
    simp only [WhirProofRounds.key,List.length_append,TranscriptFrame.encode_length,
      List.length_ofFn,size,WhirSchedule.position]
  simp only [after] at sub
  rw [point,hit,len,← eq,← List.prefix_iff_eq_take.mp sub,WhirRootReader.digest_eq]

variable [NeZero k] (pub : Public n m k)

def selectors : Selectors :=
  let l := initial pr pub
  ⟨fun x => WhirAuxMask.readRoot (x.take (WhirInitialReplay.offset pr pub)),
    point pr (constant l) 0 2,point pr (loc1 pr l) 1 3,point pr (loc2 pr l) 2 3⟩

def Matches (c : Cache) (a : Parent) (p : Wire k) (o : Output k) (tr : Trace)
    (x : Input) (v : Decoded) :=
  let i := inst pub a p (stage pub a p o.batch o.lin o.fold) o.beta
  (o.preEta <+: x → v.parent = a ∧ v.base = sourceWord i c) ∧
  (WhirRepresentative.first p o tr <+: x →
    v.first = extWord pub.ctx 1 c p.proof.initial.msg.nextRoot 13 3) ∧
  (WhirRepresentative.second p o tr <+: x →
    v.second = extWord pub.ctx 2 c p.proof.second.msg.nextRoot 12 3) ∧
  (WhirRepresentative.third p o tr <+: x →
    v.third = extWord pub.ctx 3 c p.proof.third.msg.nextRoot 13 1)

variable (z : Geometry g) (q fuel : ℕ) (init : Check (Parent × Wire k))
    {w : World} {a : Parent} {p : Wire k} {o : Output k} {tr : Trace}

abbrev prog := program pr pub q fuel init (empty z)

theorem parts (hit : Reached z pr pub q fuel init w a p o tr) :
    let log := (history (step k) q (prog pr pub z q fuel init) w).2
    Passed w log (WhirForkVerifier.verify pr pub a p fuel) o ∧
    Passed w log (run pr pub q fuel (empty z) a p o) tr := by
  let f := fun a p o => next (run pr pub q fuel (empty z) a p o) fun _ => .pure (some ())
  obtain ⟨_,mid,tail⟩ := WhirForkVerifier.segment pr pub q init fuel f w a p o hit.1
  obtain ⟨v,ok,_⟩ := split tail
  have eq : some v = some tr := ok.1.symm.trans hit.2
  exact ⟨mid,Option.some.inj eq ▸ ok⟩

theorem correct (hit : Reached z pr pub q fuel init w a p o tr)
    (clean : ¬ Collision (final z pr pub q fuel init w)) (x : Input) :
    let c := final z pr pub q fuel init w
    Matches pub c a p o tr x (decode pr pub.ctx (selectors pr pub) x c) := by
  intro c
  obtain ⟨mid,tail⟩ := parts pr pub z q fuel init hit
  have len := WhirNonceOffsets.start pr pub (step k) (prog pr pub z q fuel init) q mid
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p (step k) (prog pr pub z q fuel init) q mid
  obtain ⟨r,hr,rest⟩ := split tail
  obtain ⟨s,hs,rest⟩ := split rest
  obtain ⟨t,ht,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have l0 := WhirNonceLocator.beginAt len
  have l1 := WhirNonceLocator.advance _ 0 hr l0
  have l2 := WhirNonceLocator.advance _ 1 hs l1
  refine ⟨?_,?_,?_,?_⟩
  · intro sub
    have last := acc.path.fourth
    rw [acc.key,acc.eta,acc.post] at last
    have off : WhirInitialReplay.offset pr pub = o.preEta.length := by
      rw [WhirInitialReplay.offset,← len,(WhirGateLoop.receipt last).1,Nat.add_sub_cancel]
    have mask : (selectors pr pub).mask x = p.root := by
      simp only [selectors]
      rw [off,← List.prefix_iff_eq_take.mp sub,← acc.key,acc.framed,
        WhirSharedPath.suffix,← List.append_assoc,WhirAuxMask.read_root]
      rfl
    have child : (WhirAuxFork.child pr a w).input <+: x := by
      apply List.IsPrefix.trans _ sub
      rw [← acc.initial,← acc.key]
      exact (List.prefix_append _ _).trans ((WhirGateLoop.receipt acc.path.first).2.trans
        ((List.prefix_append _ _).trans ((WhirGateLoop.receipt acc.path.second).2.trans
          ((List.prefix_append _ _).trans ((WhirGateLoop.receipt acc.path.third).2.trans
            (List.prefix_append _ _))))))
    have seed : c (WhirAuxFork.key pr a) = some (WhirAuxFork.read pr x) := by
      obtain ⟨rest,eq⟩ := child
      obtain ⟨suffix,head⟩ := WhirAuxFork.child_header pr a w
      rw [← eq,head,List.append_assoc,WhirAuxFork.quoted]
      exact WhirAuxFork.cached pr a w (step k) (prog pr pub z q fuel init) q acc.forked
    have sel : WhirForkCache.select pr x c = a :=
      WhirFirstReader.select pr clean seed (fun _ => Iff.rfl)
    refine ⟨sel,?_⟩
    simp only [decode,sel,mask]
    rfl
  · intro sub
    exact congrArg (fun root => extWord pub.ctx 1 c root 13 3) (point_at _ 0 hr l0 x sub)
  · intro sub
    exact congrArg (fun root => extWord pub.ctx 2 c root 12 3) (point_at _ 1 hs l1 x sub)
  · intro sub
    exact congrArg (fun root => extWord pub.ctx 3 c root 13 1) (point_at _ 2 ht l2 x sub)

def Ready (u : World) :=
  WhirKeyCache.Stable (step k) (prog pr pub z q fuel init) q pr pub.ctx (selectors pr pub) u ∧
  ¬ Collision (final z pr pub q fuel init u)

/-- Common loss for all subsequent scalar analyses. -/
theorem ready (hq : q ≤ 2^46) :
    law {u | ¬ Ready pr pub z q fuel init u} ≤ 1 / 2^369 := by
  let s := prog pr pub z q fuel init
  have small := WhirKeyCache.stability (step k) s q pr pub.ctx (selectors pr pub) hq
  have col := WhirFirstCache.collision (step k) s q
  have bound := col.trans ((WhirFirstCache.smaller q).trans
    ((le_mul_of_one_le_left bot_le (by norm_num : (1 : ENNReal) ≤ 9)).trans
      (WhirKeyCache.numeric q hq)))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add small bound).trans ?_))
  · intro u no
    exact or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun h' => no ⟨not_not.mp h,h'⟩
  · apply le_of_eq
    rw [← ENNReal.add_div,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness),one_add_one_eq_two,← pow_succ,mul_one]

theorem frozen (hit : Reached z pr pub q fuel init w a p o tr)
    (good : Ready pr pub z q fuel init w)
    (x : Input) (hx : WhirSharedMachine.seen (step k) x q (prog pr pub z q fuel init) w = true) :
    let old := WhirStoppedCache.frozenCache (step k) (prog pr pub z q fuel init) q x w
    Matches pub (final z pr pub q fuel init w) a p o tr x
      (decode pr pub.ctx (selectors pr pub) x old) := by
  dsimp only
  rw [good.1 x hx]
  exact correct pr pub z q fuel init hit good.2 x

theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ 1 / 2^132 ∧
      ∀ u ∉ exc, ∀ a p o tr, Reached z pr pub q fuel init u a p o tr →
        WhirCausalOod.Checks q pub.ctx (setup pr pub q (empty z))
          (final z pr pub q fuel init u) p.proof tr := by
  obtain ⟨e,sz,ok⟩ := WhirCausalOod.continuation (step k) (prog pr pub z q fuel init)
    q pub.ctx (setup pr pub q (empty z))
  refine ⟨e,sz.trans (WhirCausalOod.numeric q hq),?_⟩
  intro u out a p o tr hit
  let data := stage pub a p o.batch o.lin o.fold
  exact ok u out fuel (inst pub a p data o.beta) data o.beta o.eta o.post p.proof o.table tr
    (parts pr pub z q fuel init hit).2

end
end FormalProof4FHE.HasteBoots.WhirCausalTrace
