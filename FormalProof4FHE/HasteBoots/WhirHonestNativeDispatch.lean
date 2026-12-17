module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePreparation
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySampling

@[expose] public section
/-! Complete the request header and proof body after generating the proof.
The initial lookup producer must be unchanged by these two writes. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeDispatch
open InputIndexedOracle NativeTranscript
open WhirHonestStreamDesign (Request)
open WhirHonestHeader (Header)
open WhirHonestCompleteBody (body)
open WhirHonestCompleteCollect (base chosen sampled)
open WhirHonestCompleteCoverage (producer covered seed)
open WhirHonestCompleteIssue (Static)
open WhirHonestCompleteSize (Limits)
open WhirHonestNativePublic (Trusted verifier message envelope)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestCompleteBinding (attachHeader)
open WhirHonestQuerySampling (picked)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQuerySchedule (program task stage)
open WhirHonestRecipeSelection (FirstOnly)
open WhirPbsRows (Ciphertext)
open WhirForkVerifier (Wire)
noncomputable section

variable (r : Request) (ok : r.table.ready = true) (h : Header)
    (f : Wire r.table.design.c.k) (w : World)

def fill : Request :=
  { r with fields := fun roots => { r.fields roots with header := h, body := body f } }

theorem unchanged (first : FirstOnly r.layout) :
    producer (fill r h f) ok w = producer r ok w := by
  let u := fill r h f
  unfold producer
  rw [picked (seed u ok) (plans (base u ok)) u.advice.aux u.layout u.fields w first,
    picked (seed r ok) (plans (base r ok)) r.advice.aux r.layout r.fields w first]
  dsimp only [u,fill,seed,base]
  simp only [WhirHonestGuardedProducer.checked,WhirHonestProducerPair.generate,
    WhirHonestProducerPair.br,WhirHonestProducerPair.ks,WhirHonestCommitPlan.context]

theorem stable (a : Static r ok) : Static (fill r h f) ok :=
  ⟨a.first,a.sep,a.attempts,a.route,a.stable,a.result⟩

theorem limits (a : Limits r ok) : Limits (fill r h f) ok :=
  ⟨a.mode,a.tries,a.fuel,a.dim,a.groups,a.size,a.work⟩

theorem written (hit : sampled (fill r h f) ok w) :
    (chosen (fill r h f) ok w).h.header = h ∧ (chosen (fill r h f) ok w).h.body = body f := by
  rw [hit.header]
  exact ⟨rfl,rfl⟩

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe)
    (roots : WhirHonestNativeResult.Roots) (cursor : Fin 32265)

def parentHeader := attachHeader (verifier t v.c x y v.aux) (message t v.c x y v.aux)
  (envelope t v.c x y v.aux (WhirHonestNativeResult.binding t x y roots))
  (WhirHonestNativeResult.header WhirHonestNativeContext.gap cursor)

def send (g : Wire v.c.k) :=
  fill (setup t x y v) (parentHeader t x y v roots cursor) g

theorem admission (g : Wire v.c.k) :
    let u := send t x y v roots cursor g
    ∃ a : u.table.ready = true,
      u.install = false ∧ Limits u a ∧ Static u a ∧
      producer u a w = producer (setup t x y v) (ready t x y v) w := by
  refine ⟨ready t x y v,rfl,limits _ _ _ _ ?_,stable _ _ _ _ (settings t x y v),
    unchanged _ _ _ _ _ (settings t x y v).first⟩
  exact WhirHonestNativeBounds.limits _ _ (WhirHonestNativeSeed.shape t x y v)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeDispatch
