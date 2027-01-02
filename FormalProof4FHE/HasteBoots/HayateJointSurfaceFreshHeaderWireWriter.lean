module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireBatched

@[expose] public section
/-! Follow the tuple and its borrowed fields through the actual message arguments. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Request)
open HayateSetupBytes (Roots Switching)
open NativePrefixCodec (Codec)
open NativeRootMessage (Digest)
open HayatePayload (ordinal)
open WhirMultiProof (Raw)
open HayateLocations (Version)
open HayateStatementWords (Cipher Gate Acc Mask Lut)
open Wire (Bytes)
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 56000
namespace MachineCode.Blocks.Fresh
variable {α : Type} {n k : Nat} {v : Version} {cell : Datum} {cells : List Datum}
    {xs : List α} {mem : Heap} {out : Bytes}
open HayateParentBytes (direct Primary Secondary gates starts carries
  initialCount carryCount gateCount)
open HayateStatementWords (mask table accumulator gate)
open NativeByteCodec renaming digest → headerDigest
open WhirProofBytes (word)
variable {small : k ≤ 1024} {read : HeaderField} {put : α → Datum} {c : Codec α}

def derefHeader (mem : Heap) (x : Datum) : Option Datum :=
  match x with
  | .pointer _ none => borrowOne mem x
  | .pointer _ (some _) => (borrowSlice mem x).map Datum.vector
  | _ => some x

def headerFields (mem : Heap) : List Datum → Option (List Datum)
  | [_,_,tuple₀] => do
    let .tuple fields ← borrowOne mem tuple₀ | none
    fields.mapM (derefHeader mem)
  | _ => none

def wireFields : HeaderSite → List Datum → Option Bytes
  | .direct => wireDirect
  | .fused => wireFused
  | .prefixed => wirePrefixed
  | .single => wireSingle
  | .batched => wireBatched

def tupleWriter : HeaderWriter :=
  fun h m args => (headerFields m args).bind (wireFields h)

theorem deref_one {d : Datum} (hit : borrowOne mem cell = some d) :
    derefHeader mem cell = some d := by
  cases cell <;> try contradiction
  case pointer p l => cases l <;> first | contradiction | exact hit

theorem deref_slice (hit : borrowSlice mem cell = some cells) :
    derefHeader mem cell = some (.vector cells) := by
  cases cell <;> try contradiction
  case pointer p l =>
    cases l
    · contradiction
    rw [derefHeader,hit]
    rfl

theorem header_fields {x y ptr : Datum} {ds : List Datum}
    (tuple₀ : borrowOne mem ptr = some (.tuple ds))
    (fields : ds.mapM (derefHeader mem) = some cells) :
    headerFields mem [x,y,ptr] = some cells := by
  rw [headerFields,tuple₀,Option.bind_eq_bind,Option.bind_some]
  exact fields

theorem tuple_written {site : HeaderSite} {args : List Datum}
    (fields : headerFields mem args = some cells)
    (encoded : wireFields site cells = some out) :
    tupleWriter site mem args = some out := by
  rw [tupleWriter,fields,Option.bind_some,encoded]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
