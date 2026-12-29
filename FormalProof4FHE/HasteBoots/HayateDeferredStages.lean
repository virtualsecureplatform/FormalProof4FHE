module
public import FormalProof4FHE.HasteBoots.HayateDeferredLayout

@[expose] public section
/-!
# Verifier preflight for sparse requests

The request count, stage lengths and support all come from the
ordered parent table lists. The checks admit stage-dependent
query counts. No unauthenticated row index is added to a stage.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredStages

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open TranscriptFrame (Frame decodeAll)
open NativePrefixCodec (Codec usize fixed product readCount)
open NativeUsizeMessage (Usize)
open NativeExactCodec (read)
open WhirMultiProof (Raw raw array baseValue)
open WhirProofBytes (word)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K basis)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


open HayateMessageBytes (tuple extension)
open HayatePayload (Stream child parent fields atSlot get found collect collected prefixed ordinal)
open HayateMessageRead (Supplied supplied both both_eq pair_eq whenReady ready mask masked slots)
open NativeByteCodec (digest)
open NativeRootMessage (Digest)
open WhirProofBytes (index Vec Index)
open NativePrefixCodec (vector)
open HayateOpeningScript (Replies)
open HayateBatchFold (Requests)
open HayateBatchScript (Batch bill)
open HayateBatchPrefix (visible)
open HayateStageMessages (published)
open HayateWhirMessages (atTime)
open HayateReadRows (Plan)
open HayateReadBatch (stage)
open HayateStagePrefix (Size)
open HayateOpeningMessages (lift plain)
open HayateAnnouncements (Body Lift Plain)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirEnvelope (optional)
open HayateBase (up)
open HayateAtomic (F)

open HayateDeferredBytes (Question Questions Tables Evaluations Transforms)
open HayateMatrix (Point Table)
open WhirSharedSumcheck (dot)
open WhirAuxLinear (combine)
open Finset
open HayateDeferredWeights (coefficient)
variable {r : ℕ}
open HayateReadOpening (Entry)

open HayateDeferredOrder (Column Stage Stages)
open HayateDeferredBytes (Layout)
open HayateDeferredWeights (point)
variable {p : Plan r}

open HayateDeferredLayout (Source QueryOK Fits Values sub item empty readSource)

variable (u : Source p)

abbrev count := u.claim.1.val.length
abbrev Slot := Fin (count u)
def tables (s : Slot u) := u.claim.1.val[s.val].val
def queries (s : Slot u) := sub u.claim.2.1 s.val
def original (s : Slot u) := sub u.claim.2.2 s.val
def physical (s : Slot u) := sub u.physical s.val
def ntt (s : Slot u) : Option Usize :=
  u.transforms.bind (fun t => item t s.val none)

abbrev Pos (s : Slot u) := Fin (tables u s).length

def index (s : Slot u) (j : Pos u s) := (tables u s)[j.val].val

def forTable (i : Fin p.count) := u.layout.map fun l => l i

structure Checked (s : Slot u) (j : Pos u s) (i : Fin p.count) : Prop where
  parent : (sub (original u s) j.val).val.length = (queries u s).val.length
  rows : (sub (physical u s) j.val).val.length = (queries u s).val.length
  valid : ∀ k : Fin (queries u s).val.length,
    Values (forTable u i) (p.layout.rows i) (queries u s).val[k.val]
      (sub (sub (physical u s) j.val) k.val) (sub (sub (original u s) j.val) k.val)

structure Good (s : Slot u) : Prop where
  nonempty : 0 < (tables u s).length
  unique : (tables u s).Nodup
  asked : 0 < (queries u s).val.length
  shape : ∀ q ∈ (queries u s).val, QueryOK p.layout.lift q
  parent : (original u s).val.length = (tables u s).length
  rows : (physical u s).val.length = (tables u s).length
  blocks : ∀ k ∈ ntt u s, k.val = 1024
  bounded : ∀ j, index u s j < p.count
  checked : ∀ j, Checked u s j ⟨index u s j,bounded j⟩

structure Valid (lift : Bool) : Prop where
  mode : p.layout.lift = lift
  nonempty : 0 < count u
  questions : u.claim.2.1.val.length = count u
  values : u.claim.2.2.val.length = count u
  rows : u.physical.val.length = count u
  ntt : ∀ t ∈ u.transforms, t.val.length = count u
  grouped : u.layout.isSome = lift
  layout : ∀ l ∈ u.layout, ∀ i, Fits (p.layout.rows i) (l i)
  stage : ∀ s, Good u s

def column (s : Slot u) (h : Good u s) (j : Pos u s) : Column p :=
  ⟨⟨index u s j,h.bounded j⟩,(sub (physical u s) j.val).val⟩

def stageAt (s : Slot u) (h : Good u s) : Stage p :=
  ⟨(ntt u s).isSome,(queries u s).val,List.ofFn (column u s h)⟩

theorem sized (s : Slot u) (h : Good u s) :
    HayateDeferredPadding.Sized (stageAt u s h) := by
  intro j
  have lt : j.val < (tables u s).length := by
    simpa only [stageAt,List.length_ofFn] using j.isLt
  simp only [stageAt,List.getElem_ofFn]
  exact (h.checked ⟨j.val,lt⟩).rows

theorem column_read (s : Slot u) (h : Good u s) (j : Pos u s) :
    (stageAt u s h).columns[j.val]? = some (column u s h j) ∧
      (column u s h j).table.val = (tables u s)[j.val].val ∧
      Checked u s j (column u s h j).table := by
  refine ⟨?_,rfl,h.checked j⟩
  simp [stageAt,j.isLt]

variable {lift : Bool}

def stages (h : Valid u lift) : Stages p := List.ofFn fun s => stageAt u s (h.stage s)

theorem at_stage (h : Valid u lift) (s : Slot u) :
    (stages u h)[s.val]? = some (stageAt u s (h.stage s)) := by
  simp [stages,s.isLt]

theorem bounded (h : Valid u lift) :
    (stages u h).qmax < 2^64 ∧
      ∀ s : Fin (stages u h).length, HayateDeferredPadding.Sized (stages u h)[s.val] := by
  constructor
  · apply HayateDeferredPadding.fits
    intro a ha
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp ha
    exact (queries u s).property
  intro s
  obtain ⟨t,eq⟩ := List.mem_ofFn.mp (List.getElem_mem (l := stages u h) s.isLt)
  rw [← eq]
  exact sized u t _

end
end FormalProof4FHE.HasteBoots.HayateDeferredStages
