module
public import FormalProof4FHE.HasteBoots.WhirCarrySchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirInitialReplay
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirGatePlan (count)
open WhirGateLoop (receipt)
open WhirAuxWire (Path Proof)
open WhirPriorScalars (Request View Ready back)
open WhirTotalView (view bad ready prefix_view)
open WhirForkPath (Public context planFor)
open WhirForkCache (fallback)
open WhirForkVerifier (Wire Output Accepted)
open WhirSharedSumcheck (etaTag)
open WhirRowReplay (stride)
open WhirSharedMachine (history shared)
open WhirAuxFork (Parent)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)

def schedule (a : Parent) := WhirGatePlan.stage pr (planFor pr pub a)
def prior := WhirStageReplay.third (schedule pr pub fallback)
def offset := WhirNonceOffsets.initial pr pub - stride pr etaTag
def requests : Fin (count 0 k+4) → Request := Fin.cons ⟨etaTag,offset pr pub⟩ (prior pr pub)

variable {u : World} {log : List Observation} (a : Parent) (p : Proof k)
    (path : Path pr (context pr pub a) u log p)

theorem replay (good : u ∉ bad) :
    let key := path.c ++ path.later
    WhirStageReplay.restore pr (schedule pr pub a) key (view pr key (prior pr pub) u) =
      (WhirAuxWire.data pr (context pr pub a) p path Fin.elim0,path.beta) := by
  let s := context pr pub a
  let tr := WhirAuxWire.trace pr s p path
  let key := path.c ++ path.later
  have size := (receipt path.first).1
  rw [WhirAuxWire.lin_length pr s p path] at size
  have top : path.a ++ path.gateBytes <+: key :=
    (receipt path.second).2.trans ((List.prefix_append _ _).trans
      ((receipt path.third).2.trans (List.prefix_append _ _)))
  have base : Ready pr key s.old u Fin.elim0 := fun i => Fin.elim0 i
  have big := WhirGatePlan.ready pr p.batch path.gates size (WhirAuxWire.bound s) top base
  have done := WhirStageReplay.replay pr (schedule pr pub a) tr
    (WhirGatePlan.view p.batch Fin.elim0) big
  have same := WhirBlockAccess.unique (ready pr key (prior pr pub) u good) done.eta
  change WhirStageReplay.restore pr (schedule pr pub a) key (view pr key (prior pr pub) u) = _
  rw [same]
  refine done.fromEta.trans ?_
  exact congrArg (fun d => (d,path.beta)) (WhirAuxWire.data_eq pr s p path Fin.elim0)

variable {S R : Type} {step : S → OracleMachine.Command S R} {start : S} {q : ℕ}
    {wire : Wire k} {o : Output k}

theorem restored (h : Accepted pr pub a wire step start q u o) (good : u ∉ bad) :
    WhirStageReplay.restore pr (schedule pr pub a) o.preEta (view pr o.preEta (prior pr pub) u) =
      (WhirForkVerifier.stage pub a wire o.batch o.lin o.fold,o.beta) := by
  rw [← h.key,← h.beta,← h.lin,← h.fold]
  exact replay pr pub a _ h.path good

theorem endView (h : Accepted pr pub a wire step start q u o) (good : u ∉ bad)
    (len : o.post.length = WhirNonceOffsets.initial pr pub) :
    let v := view pr o.post (requests pr pub) u
    o.post.take (offset pr pub) = o.preEta ∧ v 0 = o.eta ∧
    back pr (prior pr pub) (offset pr pub) (Fin.tail v) = view pr o.preEta (prior pr pub) u := by
  have last := h.path.fourth
  rw [h.key,h.eta,h.post] at last
  obtain ⟨size,sub⟩ := receipt last
  have eq : offset pr pub = o.preEta.length := by rw [offset,← len,size,Nat.add_sub_cancel]
  have prep := WhirAuxBatch.add_ready pr (ready pr o.post (prior pr pub) u good) last
    eq.symm le_rfl (by rw [eq,← List.prefix_iff_eq_take.mp sub])
  have same := WhirBlockAccess.unique (ready pr o.post (requests pr pub) u good) prep
  simp only [same,Fin.cons_zero,Fin.tail_cons,eq,← List.prefix_iff_eq_take.mp sub,
    prefix_view _ _ _ _ sub good,and_self]

end
end FormalProof4FHE.HasteBoots.WhirInitialReplay
