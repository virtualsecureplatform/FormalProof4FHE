module
public import FormalProof4FHE.HasteBoots.WhirHonestParentPrice

@[expose] public section
/-! A packet can be checked under a common public rule when the rule agrees at its own parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentReplay
open InputIndexedOracle NativeTranscript
open WhirForkPath (Public)
open NativeRootMessage (Digest)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output Result verify)
open WhirForkExecution (Check next)
open WhirRepresentative (empty)
open WhirConcreteDomain (geometry)
open WhirHonestAdaptivePlan (cost value charge result)
open WhirHonestParentKernel (run)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pow18 : Bool) (pr : Digest)
    (pub alt : Public n m k) (q fuel : ℕ)

def agrees (a : Parent) := pub.ctx = alt.ctx ∧ pub.circuit a = alt.circuit a ∧
  pub.br a = alt.br a ∧ pub.ks a = alt.ks a

def respond (a : Parent) (p : Wire k) : Check (Result k) :=
  next (verify pr pub a p fuel) fun o =>
  next (next (WhirRepresentative.run pr pub q fuel (empty (geometry pow18)) a p o)
    fun _ => .pure (some ())) fun _ => .pure (some (a,p,o))

set_option maxHeartbeats 1000000 in
theorem same (a : Parent) (p : Wire k) (ok : agrees pub alt a) :
    respond pow18 pr pub q fuel a p = respond pow18 pr alt q fuel a p := by
  obtain ⟨ctx,c,b,s⟩ := ok
  let z := geometry pow18
  have p0 : (WhirRepresentative.setup pr pub q (empty (geometry pow18))).first.profile = (WhirRepresentative.setup pr alt q (empty (geometry pow18))).first.profile :=
    Eq.trans (b := pr) rfl rfl
  have w0 : (WhirRepresentative.setup pr pub q (empty (geometry pow18))).first.w = (WhirRepresentative.setup pr alt q (empty (geometry pow18))).first.w := Eq.trans (b := z.w) rfl rfl
  have p1 : (WhirRepresentative.setup pr pub q (empty (geometry pow18))).second.profile = (WhirRepresentative.setup pr alt q (empty (geometry pow18))).second.profile :=
    Eq.trans (b := pr) rfl rfl
  have w1 : (WhirRepresentative.setup pr pub q (empty (geometry pow18))).second.w = (WhirRepresentative.setup pr alt q (empty (geometry pow18))).second.w := congrArg (fun x : WhirGoldFour.K => x*x) w0
  have p2 : (WhirRepresentative.setup pr pub q (empty (geometry pow18))).third.profile = (WhirRepresentative.setup pr alt q (empty (geometry pow18))).third.profile :=
    Eq.trans (b := pr) rfl rfl
  have w2 : (WhirRepresentative.setup pr pub q (empty (geometry pow18))).third.w = (WhirRepresentative.setup pr alt q (empty (geometry pow18))).third.w := congrArg (fun x => x*x) w1
  have p3 : (WhirRepresentative.setup pr pub q (empty (geometry pow18))).last.profile = (WhirRepresentative.setup pr alt q (empty (geometry pow18))).last.profile :=
    Eq.trans (b := pr) rfl rfl
  have w3 : (WhirRepresentative.setup pr pub q (empty (geometry pow18))).last.w = (WhirRepresentative.setup pr alt q (empty (geometry pow18))).last.w := congrArg (fun x => x*x) w2
  unfold respond
  simp only [verify,WhirRepresentative.run,WhirForkVerifier.stage,WhirForkVerifier.inst,ctx,c,b,s,WhirContinuation.program,WhirContinuation.one,WhirContinuation.two,
    WhirContinuation.three,WhirContinuation.finalWeights,WhirProofLoop.roundProgram,
    WhirProofLoop.saved,WhirProofLoop.shift,WhirProofLoop.startResponse,
    WhirRepresentative.response q w1,WhirRepresentative.response q w2,p0,p1,p2,p3,w0,w1,w2,w3]

def resume : Option (Parent × Wire k) → Check (Result k)
  | none => .pure none
  | some (a,p) => respond pow18 pr pub q fuel a p

theorem split (init : Check (Parent × Wire k)) :
    run pow18 pr pub q fuel init = OracleProgram.bind init (resume pow18 pr pub q fuel) := by
  unfold run WhirRepresentative.program WhirForkVerifier.pipeline next
  apply congrArg (OracleProgram.bind init)
  funext x
  cases x <;> rfl

theorem reached (a : Parent) (p : Wire k) (w : World) (v : Result k)
    (hit : value (respond pow18 pr pub q fuel a p) w = some v) :
    v.1 = a := by
  unfold respond next at hit
  rw [result] at hit
  split at hit
  · rw [result] at hit
    split at hit
    · exact congrArg Prod.fst (Option.some.inj (show some _ = some v from hit)).symm
    · cases hit
  · cases hit

end
end FormalProof4FHE.HasteBoots.WhirHonestParentReplay
