module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldGuard
public import FormalProof4FHE.HasteBoots.WhirHonestWorldReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldStage
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageWire
open WhirStageReader (Spec Message Sampled read pre lengthAt gpSize bpSize frameCuts)
open WhirPriorScalars (Request View Ready stop)
open WhirHonestFoldReader (selected Known known)
open WhirHonestStagePairBound (Correct)
open WhirAdaptiveMemory (Available)
open WhirAdaptiveStage (actual)
open WhirOtp (Memory)
open WhirHonestAdaptiveStage (Fresh)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirSharedMachine (history)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)
open WhirHonestWorldReader (reader)
noncomputable section
variable {X S R : Type} {g r a p : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) (cfg : WhirOodBinding.Config 15 2 13 106 a)

def requests (s : Spec p r) : Fin 2 → Request :=
  ![⟨tag,gpSize s⟩,⟨betaTag,bpSize s pr⟩]

def values (s : Spec p r) (msg : Message s) : View 2 :=
  ![msg.out.gamma.2,msg.out.beta.2]

def frozen (s : Spec p r) (v : View 2) : Spec p r :=
  { s with gamma := fun _ => v 0, base := fun xs => {s.base xs with beta := v 1} }

theorem prior (s : Spec p r) (msg : Message s) (w : World)
    (run : Sampled s msg pr w (history step q start w).2) :
    (∀ i, stop pr (requests pr s i) ≤ (pre s msg).length) ∧
      Ready pr (pre s msg) (requests pr s) w (values s msg) := by
  obtain ⟨len,ga,be,_⟩ := frameCuts s msg run
  have fits : ∀ i, stop pr (requests pr s i) ≤ (pre s msg).length := by
    intro i
    rw [len]
    fin_cases i <;> simp [requests,stop,lengthAt,bpSize]
    omega
  refine ⟨fits,?_⟩
  obtain ⟨fuel,passed⟩ := run
  obtain ⟨g,b,_⟩ := WhirStageExecution.receipts pr fuel msg.head msg.values msg.cross
    msg.middle msg.suffix passed
  intro i
  rw [ite_eq_left (fits i)]
  fin_cases i
  · change WhirRowSearch.sampled pr tag ((pre s msg).take (gpSize s)) _ msg.out.gamma.2
    rw [ga]
    exact (WhirGamma.completed_observed step start pr q g).2
  · change WhirRowSearch.sampled pr betaTag ((pre s msg).take (bpSize s pr)) _ msg.out.beta.2
    rw [be]
    exact (WhirGamma.completed_observed step start pr q b).2

def Local (s : Spec p r) (w : World) :=
  ∀ (groups : WhirDeltaParent.Parent → WhirLiftCache.Groups g r),
    Correct groups step start q pr ctx index cfg s w →
    ∀ (msg : Message s) (mem : Memory), ∃ rd : Input → Batch r s.t,
      WhirStageTrial.Safe groups step start q pr ctx index cfg
        (plan (lengthAt s pr) rd) (parser s.book s.j) (back s.shape pr) (builder pr s.book) w ∧
      (Sampled s msg pr w (history step q start w).2 →
       s.gamma (pre s msg) = msg.out.gamma.2 → (s.base (pre s msg)).beta = msg.out.beta.2 →
       Available step start q pr ctx index cfg w (pre s msg) mem →
       rd (pre s msg) = actual (read s pr) mem (pre s msg))

theorem bound (pick : OracleProgram.Program X) {width : X → ℕ}
    (spec : ∀ x, Spec (width x) r) :
    ∃ e : Set World, law e ≤ WhirAdaptiveJoint.budget q 20 ∧
      ∀ w ∉ e, (path pick w).length ≤ q →
        (∀ tag ∈ WhirHonestStagePrefix.labels, Fresh pick pr tag w) →
        ∀ d fuel tape, Local (g := g) step start q pr ctx index cfg
          (reader (spec (answer pick w)) d fuel tape) w := by
  let req := fun x => requests pr (spec x)
  let family := fun y : X × View 2 => frozen (spec y.1) y.2
  let sel := selected q pr pick req
  obtain ⟨e,se,ok⟩ := WhirHonestFoldGuard.bound (g := g) step start q pr ctx index cfg sel
    (width := fun y => width y.1) family
  refine ⟨e,se,?_⟩
  intro w out le fresh d fuel tape groups correct msg mem
  let x := answer pick w
  let s := reader (spec x) d fuel tape
  let y := (x,values s msg)
  refine ⟨WhirHonestFoldGuard.guarded step start q pr ctx index cfg sel family w y mem,
    ok w out y mem groups correct,?_⟩
  intro run ga be av
  have head : (pre s msg).head? = some 0 := by
    obtain ⟨p,_,_,_,_,_,_,_,_,⟨tail,eq⟩,_⟩ := av
    obtain ⟨rest,hdr⟩ := WhirDeltaParent.child_header pr p w
    change (pre (reader (spec (answer pick w)) d fuel tape) msg).head? = _
    rw [← eq,hdr]
    rfl
  obtain ⟨fits,ready⟩ := prior step start q pr s msg w run
  have key : Known sel w (pre s msg) y :=
    known q pr pick req w _ _ le head fresh fits ready
  unfold WhirHonestFoldGuard.guarded
  rw [ite_eq_left (And.intro key av)]
  change WhirHonestWorldReader.gamma (spec x) d fuel tape (pre s msg) = msg.out.gamma.2 at ga
  change WhirHonestWorldReader.beta (spec x) d fuel tape (pre s msg) = msg.out.beta.2 at be
  change actual (read (frozen (spec x) (values s msg)) pr) mem (pre s msg) =
    actual (read (reader (spec x) d fuel tape) pr) mem (pre s msg)
  simp only [actual,WhirStageReader.read,reader,ga,be]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldStage
