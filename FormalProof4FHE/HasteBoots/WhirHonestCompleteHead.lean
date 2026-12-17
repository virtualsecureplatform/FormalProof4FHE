module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteSource

@[expose] public section
/-! Verify the first main opening with the batch point drawn after the quotient commitment. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteHead
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirStageReader (Spec Message)
open WhirLiftCache (Groups)
open WhirMainColumns (combined)
open WhirMainWire (Wire first shift)
open WhirMainFold (Edge)
open WhirMainStages (opening)
open WhirMainInner (initial)
open WhirHonestCompleteColumns (Data columns tree Bound)
open WhirHonestCompleteQuotient (encoded values)
open WhirHonestCompleteSegment (Ready segment)
open WhirHonestCompleteVeil (evaluations batch indices challenge)
open WhirHonestCompleteMiddle (shifted Prefix sampled)
open WhirHonestCompleteSource (Claims Code correct)
open WhirHonestStage (Result)
open WhirVeilWire (response points cell index)
open WhirProofLoop (challenges Stage)
open WhirProofRounds (Opening)
open WhirHonestPrepare (success)
open WhirMultiProof (Quartic extValue)
open WhirOodBinding (put)
open WhirHonestShift (claimed)
noncomputable section

structure Tail where
  second : Stage 4
  op1 : Opening 4
  third : Stage 4
  op2 : Opening 4
  polys : Fin 3 → WhirPublicRounds.Poly
  final : WhirMainOpenings.Final

variable {S R : Type} {q g m p r : ℕ} (edge : Edge S R q 19 1 17 106 g)
  (w : World) (ctx pr : Digest) (fuel : ℕ) (spec : Spec p r) (msg : Message spec)
  (G : Groups m r) (src : Data G) (a : ℕ → K) (x : Result 1)

abbrev key := x.out.reply.queries.post.input

def raw := combined G (columns G src w ctx (key x)) (key x) msg.out.fold.xs

def nextState :=
  let v := opening spec msg pr
  shift edge (initial v) x.stage x.out (response (key x) (raw w ctx spec msg G src x)
    (evaluations v.tail (key x)) edge.w (challenges x.out.trace))

def packet (otp : Quartic) (tail : Fin 228 → Quartic) (t : Tail) : Wire G :=
  let v := opening spec msg pr
  ⟨otp,tail,x.stage,columns G src w ctx (key x),tree G src w ctx,values v.tail (key x),
    encoded v.tail (key x),t.second,t.op1,t.third,t.op2,t.polys,t.final⟩

structure Source : Prop where
  roots : Bound G src w
  claims : Claims (opening spec msg pr) a
  code : Code (opening spec msg pr) a edge
  cells : ∀ i j, raw w ctx spec msg G src x i j = (opening spec msg pr).row.1 (cell (key x) (index (key x) i j))

def draw := challenge pr fuel (opening spec msg pr).tail (key x) x.out.reply.post

set_option maxHeartbeats 700000 in
theorem carry (commit : (ℕ → K) → Digest) (otp : Quartic) (tail : Fin 228 → Quartic)
    (t : Tail) (z : Input × K)
    (frame : msg.suffix = WhirVeilOffsets.suffix otp tail ∧ msg.rhs = extValue otp)
    (data : Source edge w ctx pr spec msg G src a x)
    (h : Ready edge w 0 fuel (initial (opening spec msg pr)) a msg.out.second.1 commit x)
    (hz : answer (draw pr fuel spec msg x) w = some z)
    (nz : ∀ i, z.2 - points (key x) i ≠ 0) :
    let s := nextState edge w ctx pr spec msg G src x
    answer (first ctx fuel pr spec msg G (packet w ctx pr spec msg G src x otp tail t) edge) w =
      some ⟨s,z.1,commit (claimed a x.out)⟩ ∧ (put s (claimed a x.out)).Correct := by
  let s := initial (opening spec msg pr)
  have ok := correct _ _ data.claims
  have hp : Prefix w 0 fuel q edge s msg.out.second.1 x.stage x.out :=
    ⟨(WhirHonestExecute.replay w edge.profile 0 fuel 1 (put s a) 0 msg.out.second.1
      (x.stage.checks,x.out.trace) ok (2^17) rfl h.checks).1,h.reply⟩
  have eq : WhirVeilWire.blocks (key x) = x.out.reply.queries.unique :=
    indices _ _ _ (msg := x.stage.msg) (pre := WhirProofLoop.after msg.out.second.1 x.out) h.reply
  obtain ⟨run,good⟩ := segment _ _ _ _ _ _ _ _ _ ok rfl h
  constructor
  · rw [first,WhirForkExecution.guard]
    split
    case isFalse no => exact False.elim (no frame)
    rw [success]
    refine ⟨x.out,run,?_⟩
    rw [success]
    have shape := sampled _ _ _ _ _ _ _ _ _ (by decide) (by decide) hp
    rw [← eq] at shape
    refine ⟨z,batch _ _ _ _ _ _ _ _ _ _ data.roots shape hz nz,?_⟩
    rw [← h.next]
    rfl
  · refine shifted edge s _ _ _ a w 0 fuel msg.out.second.1 hp rfl good h.ood ?_
    intro j mem
    rw [← eq] at mem
    exact WhirHonestCompleteSource.fold _ _ edge data.code _ _ data.cells _ j mem

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteHead
