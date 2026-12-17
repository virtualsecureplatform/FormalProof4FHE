module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteConstruct

@[expose] public section
/-! Derive the submitted receipts from generated tables and the public size checks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteAssembly
open InputIndexedOracle NativeTranscript
open WhirHonestCompleteCollect (base price sampled)
open WhirHonestCompleteConstruct (Both pair)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestCompleteIssue (job current Static Frames Written)
open WhirHonestCompleteSize (config Limits enough)
open WhirHonestCompleteBudget (total lookup closed)
open WhirHonestCompleteFinal (Honest logOf)
open WhirHonestCompleteCoverage (producer covered)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamProfile (profile)
open WhirHonestDecoderPublic (Plan TripleFor)
open WhirHonestDecoderClaim (claim)
open WhirHonestCompleteBinding (Space compiled)
open WhirHonestCompiled (spec)
open WhirHonestQueryInputs (fixed)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire)
open OracleProgram (Program)
noncomputable section

private theorem cost {S R : Type} {q e : ℕ} (aux : WhirOodBinding.Auxiliary S R q e)
    (layout : WhirHonestLayout.Layout) (v : WhirFixedAssignment.Fixed) (w : World)
    (j : WhirHonestQuerySchedule.Job v) (extra : ℕ) :
    total (current w aux layout v j) extra = total v.base extra := rfl

variable (u : Request) (ok : u.table.ready = true) (w : World) (z : Parent)
    (g : Wire (caseAt u ok w).k) (l r : List Observation)

structure Fields : Prop where
  hl : 0 < (caseAt u ok w).gl
  hr : 0 < (caseAt u ok w).gr
  frames : Frames w u.advice.aux u.layout (fixed (base u ok)) (job u ok w) z g
  tables : Both w z (caseAt u ok w) l r

theorem assemble (small : Limits u ok) (h : Fields u ok w z g l r) :
    Written u ok w z g l r := by
  refine ⟨h.hl,h.hr,?_,h.frames,pair _ _ _ _ _ h.hl h.hr h.tables⟩
  exact (cost u.advice.aux u.layout (fixed (base u ok)) w (job u ok w) (price u ok)).le.trans
    (enough u ok small)

variable (p : Plan) (t : TripleFor p) (s : Space p t)
    {A B : Type} (left : Program A) (right : Program B) (ref : Request) (ready : ref.table.ready = true)
    (f : Wire p.base.k)

structure Submitted : Prop where
  statement : claim p.params t = u.table.design.claim
  mode : u.install = false
  limits : Limits u ok
  settings : Static u ok
  sameProducer : producer u ok w = producer ref ready w
  stageLog : covered u ok w (logOf left w)
  sameProfile : profile (caseAt u ok w) = profile p.base
  fuel : (caseAt u ok w).fuel = p.base.fuel
  mult : (spec (compiled p t s) z).claims = (spec (caseAt u ok w) z).claims
  fields : sampled u ok w → ∃ data : Wire (caseAt u ok w).k, HEq data f ∧
    Fields u ok w z data (logOf left w) (logOf right w)

theorem honest (h : Submitted u ok w z p t s left right ref ready f) :
    Honest p t s left right ref ready u w z f := by
  refine ⟨h.statement,h.limits.size,h.mode,ok,h.settings,h.sameProducer,h.stageLog,
    h.sameProfile,h.fuel,h.mult,?_⟩
  intro hit
  obtain ⟨data,eq,fields⟩ := h.fields hit
  exact ⟨data,eq,assemble _ _ _ _ _ _ _ h.limits fields⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteAssembly
