module
public import FormalProof4FHE.HasteBoots.WhirHonestParentChecked
public import FormalProof4FHE.HasteBoots.WhirHonestWorkRanked

@[expose] public section
/-! A variable observation bound for the original parent verifier. Its
response depends only on the execution parameters, so changing the
proof's history horizon does not change which requests are accepted. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkChecked
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamEightyPublic (correct)
open WhirHonestParentRegistry (rule data matchAt binding)
open WhirHonestParentReplay (respond resume same)
open WhirHonestParentSubmission (read)
open WhirHonestParentPrice (bound)
open WhirHonestParentKernel (run)
open WhirHonestParentChecked (accepted produce initial decodeAccepted)
open WhirForkVerifier (Wire)
open WhirRepresentative (step)
open WhirSharedMachine (history)
noncomputable section

set_option maxHeartbeats 1000000 in
theorem horizon {n m k : ℕ} [NeZero k] (pow18 : Bool) (pr : NativeRootMessage.Digest)
    (pub : WhirForkPath.Public n m k) (q q' fuel : ℕ) (a : WhirAuxFork.Parent) (p : Wire k) :
    respond pow18 pr pub q fuel a p = respond pow18 pr pub q' fuel a p := by
  simp only [respond,WhirRepresentative.run,WhirContinuation.program,WhirContinuation.one,
    WhirContinuation.two,WhirContinuation.three,WhirContinuation.finalWeights,
    WhirProofLoop.roundProgram,WhirProofLoop.saved,WhirProofLoop.shift,
    WhirProofLoop.startResponse]
  rfl

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (fuel : ℕ)
    {X : Type} (p : Program X) (route : X → Request) (Q : ℕ)

def forged : Set World := {w | cost p w ≤ Q ∧
  let a := route (value p w)
  accepted r parse fuel a w ∧ ¬ correct a.table}

theorem original : forged r parse fuel p route (2^42) =
    WhirHonestParentChecked.forged r parse fuel p route := rfl

def joint (q : ℕ) (fallback : WhirHonestParentRegistry.Entry r) :=
  let _ := r.nz
  run r.pow18 r.d (rule (read r parse) fallback) q fuel (produce r fuel p route)

def Counted (q t : ℕ) (u : World) :=
  ∀ fallback, WhirHonestWorkTrials.Within q (joint r parse fuel p route q fallback) t u

set_option maxHeartbeats 900000 in
theorem ranked (q t : ℕ) (room : Q + WhirHonestStreamPrice.cap ≤ q) (hq : q ≤ 2^128 + 2^120) :
    law (forged r parse fuel p route Q ∩ {u | Counted r parse fuel p route q t u}) ≤
      WhirHonestWorkRanked.risk r.pow18 q r.n t := by
  let _ := r.nz
  rcases Set.eq_empty_or_nonempty (forged r parse fuel p route Q) with empty|⟨w,_,ok,_⟩
  · rw [empty,Set.empty_inter,measure_empty]
    exact zero_le
  obtain ⟨_,_,fallback,_⟩ := decodeAccepted r parse fuel _ w ok
  let pub := rule (read r parse) fallback
  obtain ⟨e,se,he⟩ := WhirHonestWorkRanked.machine r.pow18 r.d pub q fuel
    (produce r fuel p route) t hq
  refine (measure_mono ?_).trans se
  rintro u ⟨⟨small,hit,no⟩,counted⟩
  by_contra out
  obtain ⟨a,v,d,first,hd,claim,j,o,yes,le⟩ := decodeAccepted r parse fuel _ u hit
  have matchPub := matchAt (read r parse) fallback a d hd
  have good := he u out (counted fallback) a j o
  have acceptedRun : (history (step r.k) q (run r.pow18 r.d pub q fuel
      (produce r fuel p route)) u).1 = .inr (some (a,j,o)) := by
    rw [WhirPrefixCongruence.done,WhirHonestParentReplay.split]
    change cost (OracleProgram.bind _ _) u ≤ q ∧ value (OracleProgram.bind _ _) u = _
    unfold produce
    rw [charge,charge,result,result,result,first,resume,Nat.add_assoc]
    rw [horizon r.pow18 r.d pub q bound fuel a v,same r.pow18 r.d pub (data d) bound fuel a v matchPub]
    exact ⟨(Nat.add_le_add small le).trans room,yes⟩
  have reg := (binding d a).2
  rw [← matchPub.2.1] at reg
  have right := good acceptedRun d.request.claim reg
  rw [claim] at right
  exact no ⟨right,WhirHonestStreamContactBase.canonical _ right⟩

theorem sound (q : ℕ) (room : Q + WhirHonestStreamPrice.cap ≤ q) (hq : q ≤ 2^128 + 2^120) :
    law (forged r parse fuel p route Q) ≤ WhirHonestWorkRanked.risk r.pow18 q r.n q := by
  refine (measure_mono ?_).trans (ranked r parse fuel p route Q q q room hq)
  exact fun u h => ⟨h,fun _ => WhirHonestWorkTrials.full q _ u⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkChecked
