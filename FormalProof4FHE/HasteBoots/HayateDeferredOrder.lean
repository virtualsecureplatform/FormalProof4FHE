module
public import FormalProof4FHE.HasteBoots.HayateDeferredWeights

@[expose] public section
/-!
# Sparse term enumeration

Terms are ordered by stage, by position in the stage's ordered
table list, then by physical row. Occurrences of a table in
different stages contribute separate terms. Inside a term the
lane runs faster than the query.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredOrder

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

structure Column (p : Plan r) where
  table : Fin p.count
  values : List (Vec Raw)

structure Stage (p : Plan r) where
  transform : Bool
  queries : List Question
  columns : List (Column p)

variable {p : Plan r}

abbrev Stages (p : Plan r) := List (Stage p)

namespace Stage

variable (s : Stage p)

def physical (j : Fin s.columns.length) := p.layout.rows s.columns[j.val].table

def numRows := ∑ j, s.physical j

def locate (j : Fin s.numRows) := (finSigmaFinEquiv (n := s.physical)).symm j

def slot (j : Fin s.columns.length) (k : Fin (s.physical j)) : Fin s.numRows :=
  finSigmaFinEquiv (n := s.physical) ⟨j,k⟩

theorem locate_slot (j : Fin s.columns.length) (k : Fin (s.physical j)) :
    s.locate (s.slot j k) = ⟨j,k⟩ := WhirLookupLayout.unpack _ _

theorem offset (j : Fin s.columns.length) (k : Fin (s.physical j)) :
    (s.slot j k).val = WhirTableRows.offset s.physical j + k.val := by
  rw [slot,finSigmaFinEquiv_apply]
  rfl

def address (j : Fin s.numRows) :=
  p.global s.columns[(s.locate j).1.val].table (s.locate j).2

def cellValue (cell : Σ j, Fin (s.physical j)) (idx : ℕ) : K :=
  let values := s.columns[cell.1.val].values
  let lane := 8*cell.2.val + idx%8
  up (baseValue (((values[idx/8]?).bind fun v => v.val[lane]?).getD 0))

def value (j : Fin s.numRows) (idx : ℕ) := s.cellValue (s.locate j) idx

def weight (d : ℕ) (idx : ℕ) (x : ℕ) : K :=
  match s.queries[idx/8]? with
  | some q => coefficient d (d-3) s.transform q ⟨idx%8,Nat.mod_lt _ (by decide)⟩ x
  | none => 0

theorem address_slot (j : Fin s.columns.length) (k : Fin (s.physical j)) :
    s.address (s.slot j k) = p.global s.columns[j.val].table k := by
  exact congrArg (fun cell : Σ i, Fin (s.physical i) =>
    p.global s.columns[cell.1.val].table cell.2) (s.locate_slot j k)

theorem value_slot (j : Fin s.columns.length) (k : Fin (s.physical j))
    (q : ℕ) (l : Fin 8) :
    s.value (s.slot j k) (q*8+l.val) =
      up (baseValue (((s.columns[j.val].values[q]?).bind fun v =>
        v.val[8*k.val+l.val]?).getD 0)) := by
  rw [value,locate_slot]
  simp only [cellValue,show (q*8+l.val)/8 = q by omega,
    show (q*8+l.val)%8 = l.val by omega]

theorem weight_slot (d q : ℕ) (l : Fin 8) (a : Question) (h : s.queries[q]? = some a) :
    s.weight d (q*8+l.val) = coefficient d (d-3) s.transform a l := by
  funext x
  simp only [weight,show (q*8+l.val)/8 = q by omega,
    show (q*8+l.val)%8 = l.val by omega,h,Fin.eta]

end Stage

namespace Stages

variable (v : Stages p)

def heights (s : Fin v.length) := v[s.val].numRows

def total := ∑ s, v.heights s

def qmax := (v.map fun s => s.queries.length).foldr max 0

def locate (j : Fin v.total) := (finSigmaFinEquiv (n := v.heights)).symm j

def slot (s : Fin v.length) (k : Fin (v.heights s)) : Fin v.total :=
  finSigmaFinEquiv (n := v.heights) ⟨s,k⟩

theorem locate_slot (s : Fin v.length) (k : Fin (v.heights s)) :
    v.locate (v.slot s k) = ⟨s,k⟩ := WhirLookupLayout.unpack _ _

theorem offset (s : Fin v.length) (k : Fin (v.heights s)) :
    (v.slot s k).val = WhirTableRows.offset v.heights s + k.val := by
  rw [slot,finSigmaFinEquiv_apply]
  rfl

def size : Size := ⟨v.length,v.total,v.qmax,8⟩

def atCell (cell : Σ j, Fin (v.heights j)) (i : ℕ) := v[cell.1.val].value cell.2 i

def request (d : ℕ) : HayateReadOpening.Query r v.size where
  stage j := (v.locate j).1
  addr j := v[(v.locate j).1.val].address (v.locate j).2
  weights j s := v[s.val].weight d j.val
  claims j i := v.atCell (v.locate j) i.val

def entry (d : ℕ) : Entry r := ⟨v.size,v.request d⟩

theorem address (d : ℕ) (s : Fin v.length) (k : Fin (v.heights s)) :
    (v.request d).stage (v.slot s k) = s ∧
    (v.request d).addr (v.slot s k) = v[s.val].address k := by
  exact ⟨congrArg Sigma.fst (v.locate_slot s k),
    congrArg (fun cell : Σ j, Fin (v.heights j) => v[cell.1.val].address cell.2)
      (v.locate_slot s k)⟩

theorem claim (d : ℕ) (s : Fin v.length) (k : Fin (v.heights s))
    (i : Fin (v.qmax*8)) :
    (v.request d).claims (v.slot s k) i = v[s.val].value k i.val := by
  change v.atCell (v.locate (v.slot s k)) i.val = _
  rw [locate_slot]
  rfl

end Stages
end
end FormalProof4FHE.HasteBoots.HayateDeferredOrder
