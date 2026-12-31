module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeTransfer
public import FormalProof4FHE.HasteBoots.HayateJointFlowReached

@[expose] public section
/-! Verify the exact parent and child frames of each token visit.
Outside the history reader, message parsing ignores the auxiliary event list. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateGkr (Output)
open HayateHistory (Page)
open HayateBranches (announced)
open NativeBatch.Engine.Context (before circuit ReaderConfig)
open Joint.Early (Header Display)
open Circuit Circuit.Replay
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Notice
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {a : Setup}

open HayatePayload (Stream parent child)
open HayateReadPhases (Registry mid middle)
open HayateMultiplicity (Provided)
open HayateGkrMessages (Sent)
variable {f : Fields task}
open HayatePayload (atSlot)
open HayateRepresentable (serial mapped taken)
open HayateReadProducts (start afterMain one common readGate readPrefix readProduct readKeys readGates)
open HayatePackedMessages (Offset Posted)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMessageRead (both pair_eq)
open HayateLocations (Version)

open NativeBatch.Engine (Context)
open Joint.ByteOracle (Outer outer Hash enc)
open Joint.ByteOracle.Xof (receipt response)
open InputIndexedOracle (World)
open Joint.ByteOracle.Xof.Deferred (Request load messages)
open WhirTableSlots (Tables)
variable {L : ℕ} {off : ℕ} {cfg : NativeBatch.Manifest.Config}
    {source : Parser.Source k} {previous : Fin task.schedule.length →
      (Outer L → HayateProfiles.Tape) → Outer L → K}
    {body : task.P} {draw : Fin task.schedule.length → Outer L}
    {claim : Statement k} {xs : Stream}

open HayateParentBytes (Primary Secondary direct readMain readKey main_exact key_exact)
open HayateParentRoots (mainRoots keyRoots)
open HayatePublicClaim (recorded)
open HayateSetupBytes (Roots)
open HayateStatementWords (Key)
open Joint.Early (Preview)
open HayateJointOrder (Witness)
open WhirMultiProof (Descriptor)
variable {n t late : ℕ} {e : HayateDelayed.Plan} {u : Tables t} {v : Version}

namespace Headers
open HayatePublicClaim (normal)
open HayateParentBytes (name secondary)
variable {small : k ≤ 1024} {pk : HayateStatementWords.Key}
    {r : ℕ} {req : Request r} {pf : Vectors.Proof} {w : World}

variable (h : Session v k)

namespace Session
variable {rotate : Bool} {s : Spec (Vectors.index rotate) k goal} {fmt : Fields s}
    {p : Layout fmt} {request : Request s.r} {keys : List (Hash L)}
    {doc : s.P} {addr : Fin s.schedule.length → Outer L}
    {prior : Fin s.schedule.length → (Outer L → HayateProfiles.Tape) → Outer L → K}

open CircuitFlow (snapshot Ready Visit Logged)
open Joint.ByteOracle.Xof.Deferred (early slot)
open HayateRustTokens (Trace Token)
variable {x y : HayateFlow.Cursor} {ts : List Token} {calls : List Wire.Bytes}

def informed (small : k ≤ 1024) (p : Layout fmt)
    (addr : Fin s.schedule.length → Outer L) (a : Setup) (w : World)
    (x : HayateFlow.Cursor) (ts : List Token) (doc : s.P) (xs : Stream) :=
  ∀ j : Fin s.schedule.length, j.val < before s →
    ∀ state, Visit w x ts j.val (outer L (addr j)) state →
      let z := snapshot state (outer L (addr j)) []
      h.frame small rotate z ∧
        p.transmitted a doc (List.ofFn (response L w ∘ addr)) xs z j.val

theorem drawn (sent : h.informed small p addr a w x ts doc xs)
    (j : Fin s.schedule.length) (lt : j.val < before s)
    {state : CircuitFlow.Park} (visit : Visit w x ts j.val (outer L (addr j)) state)
    (events : List HayateHistory.Event) :
    let z := snapshot state (outer L (addr j)) events
    h.frame small rotate z ∧
      p.transmitted a doc (List.ofFn (response L w ∘ addr)) xs z j.val := by
  have actual := sent j lt state visit
  cases state <;> exact actual

theorem prefix_seen (ind : s.independent)
    (ok : (load request w a pf).Dimensions)
    (order : h.ordered rotate request pf)
    (correct : h.represents pk claim)
    (reg : s.register doc (execute s a doc (List.ofFn (response L w ∘ addr))) (normal v claim) xs)
    (run : Trace w x ts y calls) (init : Ready L (enc L) (receipt w keys) x off (slot rotate))
    (logged : Logged (enc L) (receipt w keys) w calls)
    (eq : HayateCallList.effective calls = (early addr).map (outer L))
    (sent : h.informed small p addr a w x ts doc xs) :
    (load request w a pf).prefixRead
      (fmt.build a cfg off (p.reader (sourceFor v small pk rotate)) prior)
      doc addr (response L w) (enc L) (receipt w keys) := by
  intro j lt
  have get : (early addr)[j.val]? = some (addr j) := by
    rw [early,List.getElem?_take_of_lt lt,
      List.getElem?_eq_getElem (by rw [List.length_ofFn];exact j.isLt),List.getElem_ofFn]
  obtain ⟨state,events,visit,written,aligned⟩ := CircuitFlow.reached run init logged eq get
  rw [early,List.take_take,min_eq_left lt] at aligned
  obtain ⟨frame,openings⟩ := h.drawn sent j lt visit events
  have size : j.val ≤ (List.ofFn (response L w ∘ addr)).length := by
    rw [List.length_ofFn]
    exact j.isLt.le
  have info := h.read ((List.ofFn (response L w ∘ addr)).take j.val) frame correct
  have shown := p.shown (cfg := cfg) (off := off) (previous := prior) ind j size reg info openings
  simp only [List.map_ofFn,Function.comp_def] at *
  exact ⟨_,_,written,aligned,shown,h.displays ok order,rfl⟩

end Session
end Headers

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
