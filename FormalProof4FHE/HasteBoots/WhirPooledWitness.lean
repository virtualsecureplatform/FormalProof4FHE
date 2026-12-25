module
public import FormalProof4FHE.HasteBoots.WhirPooledMeter
public import FormalProof4FHE.HasteBoots.WhirDynamicLifetime
public import FormalProof4FHE.HasteBoots.WhirPooledRanked

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledWitness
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
open WhirMultiFeedback (check)
open WhirHonestParentChecked (verify finish)
open WhirHonestWorkChecked (horizon)
open WhirHonestWorkVerifier (log)
open WhirPooledTrial (mass)
open scoped Classical
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request)

abbrev Scan := Program (Option (WhirAuxFork.Parent × Wire r.k))

/-- The search includes the winning check. Only a winning path replays it. -/
def Covers (p : Scan r) (w : World) (d : ℕ) (hit : Prop) :=
  (¬ hit ∧ value p w = none ∧ cost p w ≤ d) ∨
  (∃ a : Request, accepted r parse 9 a w ∧ ¬ correct a.table ∧
    value p w = value (initial r 9 a) w ∧
    cost p w ≤ d + cost (initial r 9 a) w ∧ cost (check r parse a) w ≤ d)

theorem receipt (a : Request) (w : World) (ok : accepted r parse 9 a w) :
    cost (verify r parse 9 a) w = cost (check r parse a) w := by
  obtain ⟨z,done⟩ := ok
  rw [WhirPrefixCongruence.done] at done
  change (log _ w).length = (log _ w).length
  rw [WhirMultiFeedback.transcript,List.take_of_length_le
    (show (log (verify r parse 9 a) w).length ≤ _ from done.1)]

variable (p : Scan r) (D : World → ℕ) (hit : World → Prop)
    (sim : ∀ w, Covers r parse p w (D w) (hit w))

include sim in
theorem replay (q : ℕ) (fallback : WhirHonestParentRegistry.Entry r) (w : World) :
    let _ := r.nz
    cost (run r.pow18 r.d (rule (read r parse) fallback) q 9 p) w ≤ 2 * D w := by
  let _ := r.nz
  dsimp only
  rw [WhirHonestParentReplay.split,charge]
  rcases sim w with ⟨_,zero,le⟩ | ⟨a,ok,_,eq,le,small⟩
  · rw [zero,resume]
    exact (show cost p w + 0 ≤ 2 * D w by omega)
  · obtain ⟨b,v,e,first,hd,claim,_⟩ := decodeAccepted r parse 9 a w ok
    let pub := rule (read r parse) fallback
    have matchPub := matchAt (read r parse) fallback b e hd
    rw [eq,first,resume,horizon r.pow18 r.d pub q bound 9 b v,
      same r.pow18 r.d pub (data e) bound 9 b v matchPub]
    rw [← receipt r parse a w ok,verify,charge,first,finish,hd] at small
    simp only [ite_eq_left claim] at small
    omega

set_option maxHeartbeats 1500000 in
include sim in
theorem bounded (q : ℕ) (md : Measurable D) (hi : q ≤ 2^128 + 2^120)
    (fits : ∀ w, 2 * D w ≤ q) :
    law {w | hit w} ≤ WhirPooledRanked.risk r.pow18 q r.n (fun w => 2 * D w) := by
  let _ := r.nz
  rcases Set.eq_empty_or_nonempty {w | hit w} with empty|⟨w,h⟩
  · rw [empty,measure_empty];exact zero_le
  obtain ⟨a,ok,_⟩ := (sim w).resolve_left (fun no => no.1 h)
  obtain ⟨_,_,fallback,_⟩ := decodeAccepted r parse 9 a w ok
  let pub := rule (read r parse) fallback
  have small := replay r parse p D hit sim q fallback
  obtain ⟨e,se,he⟩ := WhirPooledRanked.machine r.pow18 r.d pub q 9 p
    (fun w => 2 * D w) (by fun_prop) small hi
  refine (measure_mono ?_).trans se
  intro u hu
  obtain ⟨x,yes,no,eq,_⟩ := (sim u).resolve_left (fun h => h.1 hu)
  by_contra out
  obtain ⟨b,v,d,first,hd,claim,j,o,done,_⟩ := decodeAccepted r parse 9 x u yes
  have matchPub := matchAt (read r parse) fallback b d hd
  have acceptedRun : (history (step r.k) q (run r.pow18 r.d pub q 9 p) u).1 =
      .inr (some (b,j,o)) := by
    rw [WhirPrefixCongruence.done]
    refine ⟨(small u).trans (fits u),?_⟩
    change value (run r.pow18 r.d pub q 9 p) u = _
    rw [WhirHonestParentReplay.split,result,eq,first,resume,
      horizon r.pow18 r.d pub q bound 9 b v,same r.pow18 r.d pub (data d) bound 9 b v matchPub]
    exact done
  have reg := (binding d b).2
  rw [← matchPub.2.1] at reg
  have right := he u out b j o acceptedRun d.request.claim reg
  rw [claim] at right
  exact no ⟨right,WhirHonestStreamContactBase.canonical _ right⟩

end
end FormalProof4FHE.HasteBoots.WhirPooledWitness
