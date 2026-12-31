module
public import FormalProof4FHE.HasteBoots.HayateJointGuides

@[expose] public section
/-! Projected schedules remove the WHIR stage and all its
opening draws. The child draws are gamma, rho and one challenge
per variable. The two projected trees are accounted for separately. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateChecks (Log Safe)
open HayateScript (Script Runs)
open HayateRouting (native)
open HayateBase (up phi)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Circuit

open HayateAtomic (V)
open HayatePacked (nodes Shape)
open HayateMatrix (Source Certificate Point)
open HayateRegistry (Registry)
open HayateGkr (Output)
open HayateEquality (Track)

variable {r d t n g j : ℕ} {xs ys : List Bool} {X Y J T : Type}

open HayateGuide (Guide mapped)
open HayatePresentation (View)
open HayateStagePrefix (Size)
open HayateComponentPrefix (Group pair)
open HayateHalting (Fits)

variable {i : Fin 6} {a : Setup} {P : Type}

namespace Replay

open HayateSchedule (mainEarly fusedLate prefixLate keyEarly keyLate)
open HayatePackedPrefix (shared)
open HayateNative (accTrack KeyOut)

variable (b : HayateNative.Batch)

abbrev rot16 (b : HayateNative.Batch) := bill 17 (20+b.bits) 18 mainEarly (fusedLate b.gates)
abbrev rot17 (b : HayateNative.Batch) := bill 17 (20+b.bits) 18 mainEarly (prefixLate b.bits)
abbrev sw (b : HayateNative.Batch) := bill 12 (10+b.bits) 11 (keyEarly b.gates) (keyLate b.gates)
abbrev one16 := bill 17 20 18 HayateSingle.mainEarly HayateSingle.fusedLate
abbrev one17 := bill 17 20 18 HayateSingle.mainEarly HayateSingle.prefixLate
abbrev oneKey := bill 12 10 11 HayateSingle.keyEarly HayateSingle.keyLate

theorem sizes :
    (rot16 b).length = 135 + (HayateGkr.calls 17 (20+b.bits)).length + 37*b.gates ∧
    (rot17 b).length = 162 + (HayateGkr.calls 17 (20+b.bits)).length + b.bits ∧
    (sw b).length = 68 + (HayateGkr.calls 12 (10+b.bits)).length + 17*b.gates ∧
    (rot16 b).count true = 1 ∧ (rot17 b).count true = 1 ∧ (sw b).count true = 1 := by
  obtain ⟨m,cm⟩ := HayateProducts.count 17
  obtain ⟨l,cl⟩ := HayateProducts.count 7
  have f := HayateCollect.counts (List.replicate 18 false ++ List.replicate 19 false) b.gates
  have v := HayateCollect.counts (List.replicate 8 false) b.gates
  have w := HayateCollect.counts (List.replicate 9 false) b.gates
  simp only [rot16,rot17,sw,bill,calls,mainEarly,fusedLate,prefixLate,keyEarly,keyLate,
    List.length_append,List.count_append,m,cm,l,cl,f.1,f.2,v.1,v.2,w.1,w.2,
    (HayateGkr.count 17 (20+b.bits)).2,(HayateGkr.count 12 (10+b.bits)).2,
    List.length_replicate,List.count_replicate]
  simp
  omega

theorem fits : Fits (rot16 b) ∧ Fits (rot17 b) ∧ Fits (sw b) := by
  obtain ⟨x,y,z,f,h,k⟩ := sizes b
  have bits := b.limits.1
  have bound : b.gates ≤ 1024 := b.size
  have m : (HayateGkr.calls 17 (20+b.bits)).length ≤ 562 :=
    HayateGkr.small (by decide) (by omega)
  have s : (HayateGkr.calls 12 (10+b.bits)).length ≤ 562 :=
    HayateGkr.small (by decide) (by omega)
  unfold Fits
  omega

theorem single : Fits one16 ∧ Fits one17 ∧ Fits oneKey := by
  have m := HayateGkr.count 17 20
  have s := HayateGkr.count 12 10
  simp only [Fits,one16,one17,oneKey,bill,calls,HayateSingle.mainEarly,HayateSingle.fusedLate,
    HayateSingle.prefixLate,HayateSingle.keyEarly,HayateSingle.keyLate,
    List.length_append,List.count_append,m.2,s.2,List.length_replicate,List.count_replicate]
  norm_num
  omega

end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
