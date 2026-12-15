module
public import FormalProof4FHE.HasteBoots.WhirCausalFold

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalMachine
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofLoop (execute challenges after roundProgram)
open WhirForkVerifier (Wire Output stage inst)
open WhirForkPath (Public)
open WhirForkExecution (Passed Check split returned sampled)
open WhirAuxFork (Parent)
open WhirMultiProof (Cache extWord)
open WhirNonceLocator (Locator Correct constant)
open WhirDynamicSchedule (loc1 loc2 loc3)
open WhirRepresentative (Geometry step setup empty final Reached)
open WhirCausalTrace (prog parts selectors)
open WhirContinuation (Trace)
open WhirSharedMachine (history shared)
open WhirNonceOffsets (initial)
open WhirSharedPath (sourceWord)
open WhirCausalFold (Recovers schedule)
open WhirSharedSumcheck (etaTag alphaTag)
open WhirRowSearch (streamKey)
open WhirInitialReplay (offset)
open WhirTotalView (view)
open WhirGateLoop (receipt)
noncomputable section

variable {S R : Type} {g n m k q fuel : ℕ} {w : World} {log : List Observation}

theorem messages {j b d t round : ℕ} {edge : WhirOodBinding.Edge S R q b j d t g}
    {s : WhirSharedSumcheck.State K} {pre : Input}
    {p : WhirProofLoop.Stage j} {o : WhirProofLoop.Output j} {opening : List ℕ → Check Unit}
    (ok : Passed w log (roundProgram round fuel q edge s pre p opening) o) :
    Passed w log (execute edge.profile round fuel j p.checks 0 pre s.sigma) o.trace ∧
    WhirProofRounds.key round p.msg (after pre o) <+: o.reply.post := by
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨_,ex,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have sub := WhirBlockAccess.point_prefix round fuel ex
  obtain ⟨_,_,rest⟩ := split ex
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,hg,ret⟩ := split rest
  obtain rfl := returned ret
  exact ⟨hx,sub.trans (receipt (sampled edge.profile fuel hg)).2⟩

variable (pr : Digest) [NeZero k] (pub : Public n m k)

omit [NeZero k] in
theorem eta {pre post x : Input} {z : K}
    (done : WhirGamma.completed pr etaTag pre post z (shared w) log)
    (len : post.length = initial pr pub) (sub : post <+: x)
    (good : w ∉ WhirTotalView.bad) :
    view pr x (schedule pr 0 (constant (initial pr pub)) (offset pr pub) 2) w 0 = z := by
  let plan := schedule pr 0 (constant (initial pr pub)) (offset pr pub) 2
  let one := fun _ : Fin 1 => plan 0
  have size : pre.length = offset pr pub := by
    rw [offset,← len,(receipt done).1,Nat.add_sub_cancel]
  have actual : WhirPriorScalars.Ready pr x one w (fun _ => z) := by
    intro i
    simp only [one,plan,schedule,Fin.cons_zero]
    exact WhirGatePlan.from_record pr (WhirGateLoop.record done size sub)
  have earlier : WhirPriorScalars.Ready pr x one w (fun _ => view pr x plan w 0) :=
    fun _ => WhirTotalView.ready pr x plan w good 0
  exact congrFun (WhirBlockAccess.unique earlier actual) 0

theorem subkey {x y : Input} (h : x <+: y) : x <+: streamKey pr alphaTag y := by
  rw [WhirAuxFork.prefix_key]
  exact h.trans (List.prefix_append _ _)

variable (z : Geometry g) (q fuel : ℕ) (init : Check (Parent × Wire k))

def Folds (c : Cache) (a : Parent) (p : Wire k) (o : Output k) (tr : Trace) :=
  let i := inst pub a p (stage pub a p o.batch o.lin o.fold) o.beta
  let cfg := setup pr pub q (empty z)
  Recovers cfg.first.toConfig (sourceWord i c o.eta) (challenges tr.first.trace) ∧
  Recovers cfg.second.toConfig (extWord pub.ctx 1 c p.proof.initial.msg.nextRoot 13 3)
    (challenges tr.second.trace) ∧
  Recovers cfg.third.toConfig (extWord pub.ctx 2 c p.proof.second.msg.nextRoot 12 3)
    (challenges tr.third.trace) ∧
  Recovers cfg.last (extWord pub.ctx 3 c p.proof.third.msg.nextRoot 13 1)
    (challenges tr.last)

def loss (q : ℕ) :=
  1 / (2 : ENNReal)^369 + 4 * ((q : ENNReal) * (1 / 2^189))

theorem numeric (hq : q ≤ 2^46) : loss q ≤ 1 / 2^140 := by
  have l : 1 / (2 : ENNReal)^369 ≤ 1 / 2^141 :=
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 141 ≤ 369)) _
  have r : 4 * ((q : ENNReal) * (1 / 2^189)) ≤ 1 / 2^141 := by
    have le : (q : ENNReal) ≤ 2^46 := by exact_mod_cast hq
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le bot_le) bot_le).trans ?_
    apply le_of_eq
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,
      ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness),
      show (4 : ENNReal) = 2^2 by norm_num,← pow_add,← pow_add,mul_one]
  refine (add_le_add l r).trans ?_
  apply le_of_eq
  rw [← ENNReal.add_div,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness),one_add_one_eq_two,← pow_succ,mul_one]

theorem folds (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ 1 / 2^140 ∧
      ∀ u ∉ exc, ∀ a p o tr, Reached z pr pub q fuel init u a p o tr →
        Folds pr pub z q (final z pr pub q fuel init u) a p o tr := by
  let s := prog pr pub z q fuel init
  let cfg := setup pr pub q (empty z)
  let l := initial pr pub
  let off := offset pr pub
  let sel := selectors pr pub
  obtain ⟨e0,b0,h0⟩ := WhirCausalFold.block pr pub.ctx sel (step k) s q
    cfg.first.toConfig 0 (constant l) off (fun v => v.base)
  obtain ⟨e1,b1,h1⟩ := WhirCausalFold.block pr pub.ctx sel (step k) s q
    cfg.second.toConfig 1 (loc1 pr l) off (fun v _ => v.first)
  obtain ⟨e2,b2,h2⟩ := WhirCausalFold.block pr pub.ctx sel (step k) s q
    cfg.third.toConfig 2 (loc2 pr l) off (fun v _ => v.second)
  obtain ⟨e3,b3,h3⟩ := WhirCausalFold.block pr pub.ctx sel (step k) s q
    cfg.last 3 (loc3 pr l) off (fun v _ => v.third)
  let bad := {w | ¬ WhirCausalTrace.Ready pr pub z q fuel init w}
  refine ⟨bad ∪ (WhirTotalView.bad ∪ ((e0 ∪ e1) ∪ (e2 ∪ e3))),?_,?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add
      (WhirCausalTrace.ready pr pub z q fuel init hq) ((measure_union_le _ _).trans
      (add_le_add WhirTotalView.null.le ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add b0 b1))
          ((measure_union_le _ _).trans (add_le_add b2 b3))))))).trans ?_)
    apply le_trans _ (numeric q hq)
    unfold loss
    exact le_of_eq (by ring)
  intro u out a p o tr hit
  simp only [bad,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at out
  obtain ⟨ready,good,⟨n0,n1⟩,n2,n3⟩ := out
  have correct := WhirCausalTrace.correct pr pub z q fuel init hit ready.2
  obtain ⟨mid,tail⟩ := parts pr pub z q fuel init hit
  have len := WhirNonceOffsets.start pr pub (step k) s q mid
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p (step k) s q mid
  have draw := acc.path.fourth
  rw [acc.key,acc.eta,acc.post] at draw
  obtain ⟨x,hx,rest⟩ := split tail
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨_,last,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have l0 := WhirNonceLocator.beginAt len
  have l1 := WhirNonceLocator.advance _ 0 hx l0
  have l2 := WhirNonceLocator.advance _ 1 hy l1
  have l3 := WhirNonceLocator.advance _ 2 hv l2
  obtain ⟨ax,sx⟩ := messages hx
  obtain ⟨ay,sy⟩ := messages hy
  obtain ⟨av,sv⟩ := messages hv
  refine ⟨h0 u n0 ready.1 good fuel _ _ _ _ _ ax l0 ?_,
    h1 u n1 ready.1 good fuel _ _ _ _ _ ay l1 ?_,
    h2 u n2 ready.1 good fuel _ _ _ _ _ av l2 ?_,
    h3 u n3 ready.1 good fuel _ _ _ _ _ last l3 ?_⟩
  · intro key sub
    have eq := ((correct _).1 (subkey pr ((receipt draw).2.trans sub))).2
    exact (congrFun eq _).trans (congrArg _ (eta pr pub draw len sub good))
  · exact fun _ sub => (correct _).2.1 (subkey pr (sx.trans sub))
  · exact fun _ sub => (correct _).2.2.1 (subkey pr (sy.trans sub))
  · exact fun _ sub => (correct _).2.2.2 (subkey pr (sv.trans sub))

open WhirOodBinding (Root Config Pulled)
open WhirProofLoop (Word)

/-- A sufficiently large set of agreeing cosets for the OOD-selected target
recovers every close destination row that satisfies the same OOD claim. -/
theorem recover {b j d t : ℕ} {cfg : Config b j d t g} {word : Word b j}
    {alpha : Fin j → K} {dst : Root d} {x : K}
    (fold : Recovers cfg word alpha) (unique : WhirCausalOod.Unique dst x)
    (y : K) (agree : cfg.cert.A ≤
      (WhirFoldTransfer.sample cfg.w d word alpha
        (WhirBooleanRows.decode d (WhirOodBinding.select d dst.book x y).coeff)).card * 2^j)
    {row : ℕ → K} (near : dst.near row) (eval : WhirCosetEvaluation.value d row x = y) :
    Pulled (cfg.src word) alpha row := by
  rw [unique row near y eval] at agree
  exact WhirOodBinding.pull cfg.cert cfg.limit cfg.half
    (cfg.params.2.1.trans (by decide)) cfg.params.1 (WhirFoldTransfer.recover_close (fold _ agree) agree)
    (WhirOodBinding.represents_poly d row)

/-- Simultaneous final-cache OOD selection and conditional fold recovery.
The threshold on agreeing cosets is separate from the scalar analysis. -/
theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ 1 / 2^131 ∧
      ∀ u ∉ exc, ∀ a p o tr, Reached z pr pub q fuel init u a p o tr →
        let c := final z pr pub q fuel init u
        WhirCausalOod.Checks q pub.ctx (setup pr pub q (empty z)) c p.proof tr ∧
        Folds pr pub z q c a p o tr := by
  obtain ⟨e,se,he⟩ := WhirCausalTrace.machine pr pub z q fuel init hq
  obtain ⟨f,sf,hf⟩ := folds pr pub z q fuel init hq
  have le : law f ≤ 1 / 2^132 := sf.trans
    (ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 132 ≤ 140)) _)
  refine ⟨e ∪ f,(measure_union_le _ _).trans ((add_le_add se le).trans ?_),?_⟩
  · apply le_of_eq
    rw [← ENNReal.add_div,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness),one_add_one_eq_two,← pow_succ,mul_one]
  intro u out a p o tr hit
  exact ⟨he u (fun h => out (.inl h)) a p o tr hit,
    hf u (fun h => out (.inr h)) a p o tr hit⟩

end
end FormalProof4FHE.HasteBoots.WhirCausalMachine
