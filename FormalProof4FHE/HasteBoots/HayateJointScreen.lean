module
public import FormalProof4FHE.HasteBoots.HayateJointRender
public import FormalProof4FHE.HasteBoots.HayateJointJournal
public import FormalProof4FHE.HasteBoots.HayateJointAnnounced
public import FormalProof4FHE.HasteBoots.HayateInstructions

@[expose] public section
/-! A circuit reader from the visible bytes, history links and
slot commitments. A request can inspect earlier tapes from its own role.
The value at its own address is removed before decoding. -/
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

namespace Screen

def index (bytes : D ↪ Bytes) (x : Bytes) : Option D :=
  if h : ∃ d, bytes d = x then some h.choose else none

omit [DecidableEq D] in
theorem at_key (bytes : D ↪ Bytes) (x : D) : index bytes (bytes x) = some x := by
  have h : ∃ d, bytes d = bytes x := ⟨x,rfl⟩
  rw [index,dite_eq_left h,bytes.injective h.choose_spec]

def prefixKeys (bytes : D ↪ Bytes) (p : Page) (offset j : ℕ) :=
  (((p.keys.filterMap (index bytes)).drop offset).take j)

def history (bytes : D ↪ Bytes) (p : Page) (offset j : ℕ) (f : D → HayateProfiles.Tape) :=
  (prefixKeys bytes p offset j).map f

theorem earlier {bytes : D ↪ Bytes} {p : Page} {offset j : ℕ} {ns : List D} {x : D}
    (f : D → HayateProfiles.Tape) (order : prefixKeys bytes p offset j = ns.take j)
    (fresh : x ∉ ns.take j) :
    history bytes p offset j (Reader.blank f x) = (ns.map f).take j := by
  rw [history,order,← List.map_take]
  apply List.map_congr_left
  intro d hd
  have ne : d ≠ x := fun e => fresh (e ▸ hd)
  exact Function.update_of_ne ne _ _

end Screen

namespace Spec
variable (s : Spec i k goal) (a : Setup)

structure Panel where
  header : Header
  showData : Word i s.r → (s.frames a).Data

structure Scanner (D : Type) where
  bytes : D ↪ Bytes
  offset : ℕ
  parse : Fin s.schedule.length → Page → List HayateProfiles.Tape → Option (s.Panel a)
  prev : Fin s.schedule.length → (D → HayateProfiles.Tape) → D → K

variable {s a}

def Panel.probe (u : s.Panel a) (rest : SetupTail) : Label (s.frames a).Data :=
  ((u.header.probe rest i s.r).map (Option.map u.showData)).weaken (by decide)

namespace Scanner

variable (v : s.Scanner a D) (rest : SetupTail) (ns : W → Fin s.schedule.length → D)

def instruction (j : Fin s.schedule.length) (f : D → HayateProfiles.Tape) (x : D) :
    Request (s.frames a).Data :=
  ((HayateHistory.read (v.bytes x)).bind fun page =>
    Decoder.fromOption ((v.parse j page (Screen.history v.bytes page v.offset j.val f)).map
      (fun p => p.probe rest))).widen (by decide)

def reader : Reader D W (s.frames a) :=
  ⟨ns,v.prev,fun j f x => HayateInstructions.run (v.instruction rest j f x)⟩

variable {v rest ns}
variable {d : Memory χ} {enc : χ ↪ Bytes} {log : HayateConsistency.Log χ}

omit [DecidableEq D] in
theorem decoded {j : Fin s.schedule.length} {f : D → HayateProfiles.Tape} {x : D} {p : s.Panel a}
    {page : Page} (written : Journal.Written enc log (v.bytes x) page)
    (record : seen log d) (free : d.CollisionFree)
    (parsed : v.parse j page (Screen.history v.bytes page v.offset j.val f) = some p) :
    (v.instruction rest j f x).read (cache enc d) = some (p.probe rest) := by
  unfold instruction
  apply HayateFollow.Decoder.run (written.readback record free)
  rw [parsed]
  rfl

omit [DecidableEq D] in
theorem current {j : Fin s.schedule.length} {f : D → HayateProfiles.Tape} {x : D} {p : s.Panel a}
    {l : Layout s.r} (depth : FirstDepth i) (cap : s.r ≤ 1024)
    (record : seen log d) (free : d.CollisionFree)
    (parsed : (v.instruction rest j f x).read (cache enc d) = some (p.probe rest))
    (covered : Recorded p.header enc log l) :
    ((v.reader rest ns).parse j f x).read (cache enc d) =
      some (p.showData (l.source i (cache enc d))) := by
  change (((v.instruction rest j f x).read (cache enc d)).getD
    (HayateFollow.constant _ none)).read _ = _
  rw [parsed]
  change ((p.header.probe rest i s.r).read (cache enc d)).map p.showData = _
  rw [covered.recover record free rest cap depth]
  rfl

end Scanner
end Spec
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
