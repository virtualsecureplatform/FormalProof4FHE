module
public import FormalProof4FHE.HasteBoots.WhirPooledWitness
public import FormalProof4FHE.HasteBoots.WhirPooledPrice

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledReplay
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
open WhirPooledWitness (Scan Covers)
open WhirHonestStreamPrice (cap)
open WhirPooledPrice (allowance combined)
open scoped Classical
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request)

variable (p : Scan r) (D : World → ℕ) (hit : World → Prop)
    (sim : ∀ w, Covers r parse p w (D w) (hit w))


def event := {w | hit w ∨ value p w ≠ none}
def chargeAt (w : World) := D w + (toMeasurable law (event r p hit)).indicator (fun _ => cap) w

theorem measurable (md : Measurable D) : Measurable (chargeAt r p D hit) :=
  md.add (measurable_const.indicator (measurableSet_toMeasurable _ _))

theorem mean (md : Measurable D) :
    mass law (chargeAt r p D hit) = mass law D + (cap : ENNReal) * law (event r p hit) := by
  have eq : (fun w => (chargeAt r p D hit w : ENNReal)) = fun w =>
      (D w : ENNReal) + (toMeasurable law (event r p hit)).indicator
        (fun _ => (cap : ENNReal)) w := by
    funext w
    simp only [chargeAt,Nat.cast_add,Set.indicator]
    split <;> simp
  unfold mass
  rw [eq,lintegral_add_left (by fun_prop),lintegral_indicator (measurableSet_toMeasurable _ _),
    setLIntegral_const,measure_toMeasurable]

theorem fits (W : ℕ) (le : ∀ w, D w ≤ W) (w : World) : chargeAt r p D hit w ≤ W + cap :=
  Nat.add_le_add (le w) (by simp only [Set.indicator]; split <;> simp)

include sim in
theorem replay (q : ℕ) (fallback : WhirHonestParentRegistry.Entry r) (w : World) :
    let _ := r.nz
    cost (run r.pow18 r.d (rule (read r parse) fallback) q 9 p) w ≤ chargeAt r p D hit w := by
  let _ := r.nz
  dsimp only
  rw [WhirHonestParentReplay.split,charge]
  rcases sim w with ⟨_,zero,le⟩ | ⟨a,ok,_,eq,le,small⟩
  · rw [zero,resume]
    exact (show cost p w + 0 ≤ chargeAt r p D hit w by unfold chargeAt; omega)
  · obtain ⟨b,v,e,first,hd,_,_,_,_,boundCost⟩ := decodeAccepted r parse 9 a w ok
    let pub := rule (read r parse) fallback
    have matchPub := matchAt (read r parse) fallback b e hd
    rw [eq,first,resume,horizon r.pow18 r.d pub q bound 9 b v,
      same r.pow18 r.d pub (data e) bound 9 b v matchPub]
    have mem : w ∈ event r p hit := .inr (by rw [eq,first]; simp)
    rw [chargeAt,Set.indicator_of_mem (subset_toMeasurable law _ mem)]
    omega

set_option maxHeartbeats 1500000 in
include sim in
theorem bounded (W : ℕ) (md : Measurable D) (hi : W ≤ 2^128) (size : r.n ≤ 2^22)
    (le : ∀ w, D w ≤ W) :
    law (event r p hit) ≤ allowance (W+cap) +
      (mass law D + cap * law (event r p hit)) * combined := by
  let q := W+cap
  have top : q ≤ 2^128 + 2^48 := Nat.add_le_add hi (by decide)
  rw [← mean r p D hit md]
  let _ := r.nz
  rcases Set.eq_empty_or_nonempty (event r p hit) with empty|⟨w,h⟩
  · rw [empty,measure_empty];exact zero_le
  change hit w ∨ value p w ≠ none at h
  obtain ⟨a,ok,_⟩ := (sim w).resolve_left (fun no => h.elim no.1 (fun neq => neq no.2.1))
  obtain ⟨_,_,fallback,_⟩ := decodeAccepted r parse 9 a w ok
  let pub := rule (read r parse) fallback
  have small := replay r parse p D hit sim q fallback
  obtain ⟨e,se,he⟩ := WhirPooledMachine.machine r.pow18 r.d pub q 9 p
    (chargeAt r p D hit) (measurable r p D hit md) small top
  have vol := WhirPooledTrial.sum (step r.k) (run r.pow18 r.d pub q 9 p) q
    (chargeAt r p D hit) (measurable r p D hit md)
    (fun u i a => (WhirPooledExpected.live _ _ _ a).trans_le (small u))
  refine (measure_mono ?_).trans (se.trans (WhirPooledPrice.total _ _ _ size
    (by unfold q cap; omega) top _ (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)) _ vol))
  intro u hu
  change hit u ∨ value p u ≠ none at hu
  obtain ⟨x,yes,no,eq,_⟩ := (sim u).resolve_left (fun h => hu.elim h.1 (fun neq => neq h.2.1))
  by_contra out
  obtain ⟨b,v,d,first,hd,claim,j,o,done,_⟩ := decodeAccepted r parse 9 x u yes
  have matchPub := matchAt (read r parse) fallback b d hd
  have acceptedRun : (history (step r.k) q (run r.pow18 r.d pub q 9 p) u).1 =
      .inr (some (b,j,o)) := by
    rw [WhirPrefixCongruence.done]
    refine ⟨(small u).trans (fits r p D hit W le u),?_⟩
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
end FormalProof4FHE.HasteBoots.WhirPooledReplay
