module
public import FormalProof4FHE.HasteBoots.HayateParsed
public import FormalProof4FHE.HasteBoots.WhirEnvelope

@[expose] public section
/-!
# Deferred claims before the sparse opening

The parent commits to the table list, the queries and the values
for each stage. The main child supplies the physical row evaluations.
The switching child uses the parent values directly. Both children
may record per-stage virtual NTT sizes.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredBytes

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

variable {r : ℕ}

abbrev Matrix := Fin 64 → Raw
abbrev Pair := Matrix × Matrix
abbrev Question := Vec Pair
abbrev Questions := Vec (Vec Question)
abbrev Tables := Vec (Vec Usize)
abbrev Evaluations := Vec (Vec (Vec (Vec Raw)))
abbrev Claim := Tables × Questions × Evaluations
abbrev Layout := Usize × Vec (Option Usize)
abbrev Transforms := Vec (Option Usize)

def matrix : Codec Matrix := prefixed (ordinal 8) (fixed word 64 (by decide))
def question : Codec Question := vector (product matrix matrix)
def tableList : Codec Tables := vector (vector usize)
def questions : Codec Questions := vector (vector question)
def evaluations : Codec Evaluations := vector (vector (vector (vector word)))
def layout : Codec Layout := product usize (vector (optional usize))
def ntt : Codec Transforms := vector (optional usize)

def statement (p : Plan r) (ctx : Digest) : Codec Claim :=
  prefixed (digest.encode ctx ++ (fixed digest p.count p.fits).encode p.layout.commit)
    (product tableList (product questions evaluations))

theorem shape (v : Matrix) :
    matrix.encode v = 8 :: 64 :: WhirMultiProof.array raw v := by
  change ordinal 8 ++ (fixed word 64 _).encode v = _
  rw [HayatePayload.small (by decide)]
  change [_] ++ (usize.encode ⟨(List.ofFn v).length,_⟩ ++ WhirMultiProof.array raw v) = _
  have h : (⟨(List.ofFn v).length,by simp⟩ : Usize) = ⟨64,by decide⟩ :=
    Fin.ext List.length_ofFn
  rw [h]
  rfl

theorem size (v : Matrix) : (matrix.encode v).length = 514 := by
  rw [shape,List.length_cons,List.length_cons,WhirMultiProof.array_len _ WhirMultiProof.raw_len]

def claims (p : Plan r) (ctx : Digest) (slot : ℕ) (z : Page) :=
  get (parent z) "HasteBoots deferred multi-stage WHIR claims v1" slot (statement p ctx) id

theorem parent_claims (p : Plan r) (ctx : Digest) (slot : ℕ) (z : Page) (v : Claim) :
    claims p ctx slot z = some v ↔
      atSlot (parent z) "HasteBoots deferred multi-stage WHIR claims v1" slot =
        some ((statement p ctx).encode v) := by
  simp only [claims,found,id_eq,exists_eq_right]

def rows (z : Page) :=
  get (child z) "LiftWHIR deferred row evals v1" 0 evaluations id

theorem physical (z : Page) (v : Evaluations) :
    rows z = some v ↔
      atSlot (child z) "LiftWHIR deferred row evals v1" 0 = some (evaluations.encode v) := by
  simp only [rows,found,id_eq,exists_eq_right]

def rowMaps (p : Plan r) (z : Page) :=
  get (child z) "LiftWHIR deferred row layouts v1" 0 (fixed layout p.count p.fits) id

theorem layouts (p : Plan r) (z : Page) (v : Fin p.count → Layout) :
    rowMaps p z = some v ↔
      atSlot (child z) "LiftWHIR deferred row layouts v1" 0 =
        some ((fixed layout p.count p.fits).encode v) := by
  simp only [rowMaps,found,id_eq,exists_eq_right]

def virtual (z : Page) : Option (Option Transforms) :=
  match fields "WHIR deferred stage virtual NTT v1" (child z) with
  | [] => some none
  | [x] => (read ntt x).map some
  | _ => none

theorem transforms (z : Page) (v : Option Transforms) :
    virtual z = some v ↔ fields "WHIR deferred stage virtual NTT v1" (child z) =
      (v.map ntt.encode).toList := by
  unfold virtual
  cases v with
  | none =>
    cases fields "WHIR deferred stage virtual NTT v1" (child z) with
    | nil => simp
    | cons x rest => cases rest <;> simp
  | some v =>
    cases fields "WHIR deferred stage virtual NTT v1" (child z) with
    | nil => simp
    | cons x rest =>
      cases rest with
      | nil =>
        simp
        rw [NativeExactCodec.read_iff,eq_comm]
      | cons => simp

end
end FormalProof4FHE.HasteBoots.HayateDeferredBytes
