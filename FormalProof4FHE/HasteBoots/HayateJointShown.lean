module
public import FormalProof4FHE.HasteBoots.HayateJointScreen

@[expose] public section
/-! The length of the recorded history proves freshness. The
same logged address cannot mark two different positions, so blanking
the current challenge leaves all the earlier values unchanged. -/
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

open HayateLocations (Version)
open HayatePackedCertificates (blind key)
open HayatePayload (Stream)

variable {k : ℕ} {goal : Statement k → Prop}


open HayateProfiles (Tape)
open HayateErasure (Same)
open HayateRepresentable (serial)
open HayateLoop (loop Tests)

open WhirMultiProof (Cache)
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay (SetupTail)
open HayateConsistency (seen)
open HayateSide (Memory)
open Verifier (Packet)
open Experiment (Table pcs outer)
open HayateRequests (Reader)
open Joint.Early (Preview)
variable {D χ B W : Type} [DecidableEq D] {dense : ℕ}

open HayateProfiles (Tape)
open HayateHistory (Page)
open HayateFollow (Decoder)
open HayateInstructions (Request Label)
open HayateDatabase (cache)
open Joint.Early (Header Recorded)

namespace Spec
variable {s : Spec i k goal}
namespace Scanner
variable {v : s.Scanner a D} {rest : SetupTail} {ns : W → Fin s.schedule.length → D}
    {f : D → HayateProfiles.Tape} {z : W} {paper : s.Paper}
    {d : Memory χ} {enc : χ ↪ Bytes} {log : HayateConsistency.Log χ}

def traced (v : s.Scanner a D) (ns : W → Fin s.schedule.length → D)
    (f : D → HayateProfiles.Tape) (z : W) (enc : χ ↪ Bytes)
    (log : HayateConsistency.Log χ) (paper : s.Paper) :=
  ∀ j : Fin s.schedule.length, ∃ (page : Page) (p : s.Panel a),
    let past := ((List.ofFn (ns z)).map f).take j.val
    Journal.Written enc log (v.bytes (ns z j)) page ∧
    (page.keys.filterMap (Screen.index v.bytes)).drop v.offset =
      (List.ofFn (ns z)).take (j.val+1) ∧
    v.parse j page past = some p ∧ Recorded p.header enc log paper.layout ∧
    p.showData = fun y => s.render a (paper.input y) past

omit [DecidableEq D] in
theorem unique (h : traced v ns f z enc log paper) (record : seen log d)
    (free : d.CollisionFree) : Function.Injective (ns z) := by
  intro j k eq
  obtain ⟨p,_,hp,sp,_⟩ := h j
  obtain ⟨q,_,hq,sq,_⟩ := h k
  have same := hp.readback record free
  rw [eq,hq.readback record free] at same
  obtain rfl := Option.some.inj same
  have len := congrArg List.length (sp.symm.trans sq)
  simp only [List.length_take,List.length_ofFn,min_eq_left (Nat.succ_le_of_lt j.isLt),
    min_eq_left (Nat.succ_le_of_lt k.isLt)] at len
  exact Fin.ext (Nat.succ.inj len)

omit [DecidableEq D] in
theorem fresh (h : traced v ns f z enc log paper) (record : seen log d)
    (free : d.CollisionFree) (j : Fin s.schedule.length) :
    ns z j ∉ (List.ofFn (ns z)).take j.val := by
  intro mem
  obtain ⟨m,hm,e⟩ := List.mem_take_iff_getElem.mp mem
  rw [List.getElem_ofFn] at e
  have eq := congrArg Fin.val (unique h record free e)
  exact (Nat.ne_of_lt (lt_min_iff.mp hm).1) eq

theorem displayed (depth : FirstDepth i) (cap : s.r ≤ 1024)
    (h : traced v ns f z enc log paper) (record : seen log d)
    (free : d.CollisionFree) :
    (v.reader rest ns).displayed f z (cache enc d) (paper.input (paper.layout.source i (cache enc d))) := by
  intro j
  obtain ⟨page,p,written,order,parsed,cov,form⟩ := h j
  have before : Screen.prefixKeys v.bytes page v.offset j.val = (List.ofFn (ns z)).take j.val := by
    rw [Screen.prefixKeys,order,List.take_take,min_eq_left (Nat.le_succ _)]
  have key := Screen.earlier f before (fresh h record free j)
  have dec := decoded (v := v) (j := j) (rest := rest)
    (f := Reader.blank f (ns z j)) written record free (key.symm ▸ parsed)
  refine ⟨_,current (ns := ns) depth cap record free dec cov,?_⟩
  rw [form,List.map_ofFn]
  exact s.shows _ _ _

end Scanner
end Spec
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
