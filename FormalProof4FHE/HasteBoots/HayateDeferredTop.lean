module
public import FormalProof4FHE.HasteBoots.HayateDeferredEval

@[expose] public section
/-!
# Logical parent answers from recovered rows

A row map may omit a logical row or use the same physical row many
times. The high variables are evaluated after the row query. An
ordinary switching claim has one physical row and no high variables.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredTop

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
open HayateDeferredStages (Valid stages bounded)
open HayateDeferredPadding (Sized shorter weight)
open HayateDeferredWeights (atWord view action)
open WhirBatchFold (Bank)
open HayateBundles (Code Tuple)
open HayateSparse (Trace)
open HayateDeferredEval (Correct Accurate accurate reads low)
open HayateDeferredLayout (expands Top at_index)
open HayateDeferredParser (dimension readEntry Issued)
open HayateDeferredStages (Slot Pos queries ntt tables original physical forTable
  stageAt column column_read at_stage)

section
variable (p : Plan r) (a : Bank F r) (d : ℕ) (x : Bool) (q : Question) (i : Fin p.count)

def row (j : ℕ) : HayateAtomic.V :=
  if h : j < p.layout.rows i then low d x q (a (p.global i ⟨j,h⟩)) else 0

def lifted (l : Layout) : Table 3 := fun cell =>
  match item l.2 (FlatMatrixFold.index 3 cell).val none with
  | none => 0
  | some j => row p a d x q i j.val

def logical (l : Option Layout) :=
  match l with
  | none => row p a d x q i 0
  | some v => (point q 3 15).fold (lifted p a d x q i v)

def Computes (w : Vec Raw) :=
  ∀ (k : Fin (p.layout.rows i)) (j : Fin 8),
    baseValue (item w (8*k.val+j.val) 0) = low d x q (a (p.global i k)) j

theorem expanded (l : Layout) (w : Vec Raw) (fits : Fits (p.layout.rows i) l)
    (eval : Computes p a d x q i w) :
    expands l w = lifted p a d x q i l := by
  funext cell lane
  have small := (FlatMatrixFold.index 3 cell).isLt
  have lt : (FlatMatrixFold.index 3 cell).val < l.2.val.length := by
    rw [fits.2.2.2.1]
    exact small
  simp only [expands,lifted,at_index _ _ _ lt]
  cases hit : l.2.val[(FlatMatrixFold.index 3 cell).val] with
  | none => rfl
  | some j =>
    have bound : j.val < p.layout.rows i := by
      apply fits.2.2.2.2.1
      rw [← hit]
      exact List.getElem_mem _
    simp only [row,bound,↓reduceDIte]
    exact eval ⟨_,bound⟩ lane

theorem computes (l : Option Layout) (w t : Vec Raw)
    (fits : ∀ v ∈ l, Fits (p.layout.rows i) v)
    (ok : Values l (p.layout.rows i) q w t)
    (eval : Computes p a d x q i w) (lane : Fin 8) :
    logical p a d x q i l lane = baseValue (item t lane.val 0) := by
  have last := ok.2.2.2.2
  cases l with
  | none =>
    obtain ⟨size,rfl⟩ := last
    have lt : 0 < p.layout.rows i := by omega
    simp only [logical,row,lt,↓reduceDIte]
    simpa only [Nat.mul_zero,Nat.zero_add] using (eval ⟨0,lt⟩ lane).symm
  | some v =>
    rw [logical,← expanded p a d x q i v w (fits v rfl) eval]
    exact last lane

end
variable (a : Bank F r) {lift : Bool}

def TrueAnswers (u : Source p) (h : Valid u lift) :=
  ∀ (s : Slot u) (j : Pos u s) (k : Fin (queries u s).val.length) (lane : Fin 8),
    let t := (column u s (h.stage s) j).table
    logical p a (dimension lift) (ntt u s).isSome (queries u s).val[k.val] t (forTable u t) lane =
      baseValue (item (sub (sub (original u s) j.val) k.val) lane.val 0)

theorem sound (u : Source p) (h : Valid u lift)
    (ok : Correct ((stages u h).entry (dimension lift)) a (dimension lift)) :
    TrueAnswers a u h := by
  intro s j k lane
  let t := (column u s (h.stage s) j).table
  have mem := List.mem_of_getElem? (at_stage u h s)
  obtain ⟨entry,_,checked⟩ := column_read u s (h.stage s) j
  have exactColumn := accurate a (stages u h) ok _ mem _ (List.mem_of_getElem? entry)
  apply computes _ _ _ _ _ _ _ _ _ _ (checked.valid k) _ lane
  · intro v hv
    change u.layout.map (fun l => l t) = some v at hv
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp hv
    exact h.layout l hl t
  · apply reads a exactColumn k.val _ (List.getElem?_eq_getElem k.isLt)
    have small : k.val < (sub (physical u s) j.val).val.length := by
      rw [checked.rows]
      exact k.isLt
    rw [sub,at_index _ _ _ small]
    exact List.getElem?_eq_getElem _

theorem parent {ctx : Digest} {gates : ℕ} {z : Page} {e : Entry r}
    (read : readEntry p ctx lift gates z = some e)
    (ok : Correct e a (dimension lift)) :
    ∃ u : Source p, readSource p ctx lift z = some u ∧ ∃ h : Valid u lift, TrueAnswers a u h := by
  obtain ⟨u,hread,h,_,rfl⟩ := (HayateDeferredParser.decoded _ _ _ _ _ _).mp read
  exact ⟨u,hread,h,sound a u h ok⟩

end
end FormalProof4FHE.HasteBoots.HayateDeferredTop
