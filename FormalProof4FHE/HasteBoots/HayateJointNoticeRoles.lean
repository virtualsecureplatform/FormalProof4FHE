module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeKeys
public import FormalProof4FHE.HasteBoots.HayateByteReader

@[expose] public section
/-! Fix both the circuit decoder and BatchFold parser before
sampling the oracle. The only public inputs are the protocol, shape and key. -/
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

open Joint.ByteOracle.Xof.Deferred (CircuitSide slot suffixNames transition frontRun resume reported)
open Joint.ByteOracle.Xof.Submitted (hits)
open HayateLocations (Version)
open HayateStatementWords (Key)
open HayatePublicClaim (normal)
open Headers (Session sourceFor)
open Headers.Session (labeling geometry)
open CircuitFlow (Ready)
open NativeBatch
open HayateRustTokens (Trace Token)
open Wire (Bytes)
open NativeTranscript (Transcript)
variable {v : Version} {rotate : Bool} {s : Spec (Vectors.index rotate) k goal}
    {pk : HayateStatementWords.Key}
    {h : Session v k} {request : Request s.r} {w : World}
    {doc : s.P} {pf : Vectors.Proof} {keys : List (Hash L)}
    {x y dest : HayateFlow.Cursor} {ts : List Token} {calls : List Bytes}
    {addr : Fin s.schedule.length → Outer L}

structure RoleReader (v : Version) (rotate : Bool) (s : Spec (Vectors.index rotate) k goal) where
  fields : Fields s
  parser : Layout fields
  independent : s.independent
  publicKey : labeling v rotate s

def config (v : Version) (_small : k ≤ 1024) (rotate : Bool) : Manifest.Config :=
  if rotate then
    ⟨true,HayateGeometry.tables v k,by
      cases v <;> simp only [HayateGeometry.tables,HayateGeometry.stride] <;> omega,8⟩
  else ⟨false,HayateLocations.keyCount k,by unfold HayateLocations.keyCount;omega,1⟩

namespace RoleReader
variable (p : RoleReader v rotate s)

def reader (L : ℕ) (a : Setup) (small : k ≤ 1024) (pk : HayateStatementWords.Key) (off : ℕ) :
    ReaderConfig s a L :=
  p.fields.build a (config v small rotate) off (p.parser.reader (sourceFor v small pk rotate))
    fun _ f z => HayateQuantumFold.scalar (HayateByteReader.oracle (outer L) f
      (HayateByteReader.prior (outer L z)))

theorem shape {r : ℕ} {req : Request r} (small : k ≤ 1024)
    (geom : geometry v k rotate req)
    (maxRows : req.plan.layout.cap = if rotate then 8 else 1) :
    req.plan.layout.lift = rotate ∧ config v small rotate = Manifest.config req.plan := by
  cases rotate
  · change HayateGeometry.Switching k req.plan at geom
    refine ⟨geom.mode,?_⟩
    simp only [config,Manifest.config,geom.mode,geom.count,maxRows,Bool.false_eq_true,ite_false]
  change HayateGeometry.Rotation v k req.plan at geom
  refine ⟨geom.mode,?_⟩
  simp only [config,Manifest.config,geom.mode,geom.count,maxRows,ite_true]

end RoleReader

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
