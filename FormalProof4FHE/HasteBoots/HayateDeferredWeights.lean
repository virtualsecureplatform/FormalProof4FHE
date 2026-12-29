module
public import FormalProof4FHE.HasteBoots.HayateDeferredBytes

@[expose] public section
/-!
# From row-major query matrices to a BatchFold weight vector

The low three bits select a lane. The remaining address bits
select matrix pairs in order, least significant first. For a
virtual NTT stage the linear functional acts on independent
blocks of 1,024 entries. Its coefficients are the responses to
the input basis vectors.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredWeights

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

variable {d m : ℕ}

def pair (q : Question) (j : ℕ) (bit : Bool) (row col : Fin 8) : F :=
  let a := q.val[j]?.getD (0,0)
  baseValue ((if bit then a.2 else a.1) ⟨8*row.val+col.val,by omega⟩)

def point (q : Question) : (m : ℕ) → ℕ → Point m
  | 0,_ => .nil
  | n+1,j => .cons (pair q j) (point q n (j+1))

def atWord (v : Fin (2^d) → F) (j : ℕ) := if h : j < 2^d then v ⟨j,h⟩ else 0

def block (v : Fin (2^d) → F) (j : ℕ) (k : Fin 1024) :=
  atWord v ((j/1024)*1024 + k.val)

def fetch (ntt : Bool) (v : Fin (2^d) → F) (j : ℕ) :=
  if ntt then HayateTransform.ntt (block v j) ⟨j%1024,Nat.mod_lt _ (by decide)⟩
  else atWord v j

theorem add (x : Bool) (v w : Fin (2^d) → F) (j : ℕ) :
    fetch x (v+w) j = fetch x v j + fetch x w j := by
  have plus (i : ℕ) : atWord (v+w) i = atWord v i + atWord w i := by
    unfold atWord
    split <;> simp
  have eq : block (v+w) j = block v j + block w j := funext fun _ => plus _
  cases x
  · exact plus j
  simp only [fetch,ite_true,eq,map_add,Pi.add_apply]

theorem scale (x : Bool) (c : F) (v : Fin (2^d) → F) (j : ℕ) :
    fetch x (c • v) j = c • fetch x v j := by
  have scaled (i : ℕ) : atWord (c • v) i = c • atWord v i := by
    unfold atWord
    split <;> simp
  have eq : block (c • v) j = c • block v j := funext fun _ => scaled _
  cases x
  · exact scaled j
  simp only [fetch,ite_true,eq,map_smul,Pi.smul_apply]

def view (d m : ℕ) (x : Bool) : (Fin (2^d) → F) →ₗ[F] Table m where
  toFun v cell lane := fetch x v (8*(FlatMatrixFold.index m cell).val+lane.val)
  map_add' v w := funext fun _ => funext fun _ => add x v w _
  map_smul' c v := funext fun _ => funext fun _ => scale x c v _

def unit (d : ℕ) (i : ℕ) (j : Fin (2^d)) : F := if i = j.val then 1 else 0

theorem expand (v : Fin (2^d) → F) :
    ∑ i : Fin (2^d), v i • unit d i.val = v := by
  funext j
  simp [unit,Pi.smul_apply,smul_eq_mul,← Fin.ext_iff]

def coefficient (d m : ℕ) (x : Bool) (q : Question) (lane : Fin 8) (i : ℕ) :=
  up ((point q m 0).fold (view d m x (unit d i)) lane)

theorem action (v : Fin (2^d) → F) (m : ℕ) (x : Bool) (q : Question) (lane : Fin 8) :
    dot (2^d) (fun j => up (atWord v j)) (coefficient d m x q lane) =
      up ((point q m 0).fold (view d m x v) lane) := by
  let f := (HayateMatrix.linear (point q m 0)).comp (view d m x)
  have eq := congrArg (fun u => up (f u lane)) (expand v)
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_mul] at eq
  rw [dot,← Fin.sum_univ_eq_sum_range]
  simp only [atWord,dite_eq_left (Fin.isLt _),Fin.eta]
  exact eq

end
end FormalProof4FHE.HasteBoots.HayateDeferredWeights
