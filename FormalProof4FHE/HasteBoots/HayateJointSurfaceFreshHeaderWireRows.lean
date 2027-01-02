module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireStatements

@[expose] public section
/-! Distinguish scalar fields in a direct proof from vectors in the two batched formats. -/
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
open HayateParentBytes (direct Primary Secondary rotation key gates starts carries
  initialCount carryCount gateCount)
open HayateStatementWords (mask table accumulator gate)
open NativeByteCodec renaming digest → headerDigest
open WhirProofBytes (word)
variable {small : k ≤ 1024} {read : HeaderField} {put : α → Datum} {c : Codec α}

theorem tuple_zero (c : Codec α) (xs : Fin 0 → α) :
    (HayateMessageBytes.tuple c 0).encode xs = [] := rfl

theorem tuple_one (c : Codec α) (xs : Fin 1 → α) :
    (HayateMessageBytes.tuple c 1).encode xs = c.encode (xs 0) := by
  simp only [HayateMessageBytes.tuple,HayateFixedBytes.tuple,WhirMultiProof.array,
    List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem gates_one (small : 1 ≤ 1024) (c : Codec α) (xs : Fin 1 → α) :
    (gates .fused 1 small c).encode xs = c.encode (xs 0) := by
  rw [gates,ite_eq_left (show direct .fused 1 from ⟨rfl,rfl⟩)]
  exact tuple_one c xs

theorem starts_one (small : 1 ≤ 1024) (xs : Roots (initialCount .fused 1)) :
    (starts .fused 1 small).encode xs = headerDigest.encode (xs ⟨0,by decide⟩) := by
  rw [starts,ite_eq_left (show direct .fused 1 ∨ Version.fused = .prefixed from .inl ⟨rfl,rfl⟩)]
  exact tuple_one headerDigest xs

theorem starts_none (small : k ≤ 1024) (xs : Roots (initialCount .prefixed k)) :
    (starts .prefixed k small).encode xs = [] := by
  rw [starts,ite_eq_left (show direct .prefixed k ∨ Version.prefixed = .prefixed from .inr rfl)]
  exact tuple_zero headerDigest xs

theorem carries_none (small : 1 ≤ 1024) (fit : n < 2^64)
    (xs : Fin (carryCount .fused 1) → Roots n) :
    (carries .fused 1 small n fit).encode xs = [] := by
  rw [carries,ite_eq_left (show direct .fused 1 from ⟨rfl,rfl⟩)]
  exact tuple_zero (HayateSetupBytes.roots n fit) xs

theorem wire_gates (small : k ≤ 1024) (many : ¬ direct v k) (round : EncodesField read put c) :
    EncodesField (wireVec read) (headerArray put) (gates v k small c) := by
  rw [gates,ite_eq_right many]
  exact wire_array round _

theorem wire_starts (small : k ≤ 1024) (many : ¬ direct .fused k) :
    EncodesField (wireVec wireRoot) (headerArray rootWord) (starts .fused k small) := by
  have hd : ¬ (direct .fused k ∨ Version.fused = .prefixed) := by
    rintro (h|h)
    · exact many h
    cases h
  rw [starts,ite_eq_right hd]
  exact wire_array wire_root _

theorem wire_carries (small : k ≤ 1024) (many : ¬ direct v k) (fit : n < 2^64) :
    EncodesField (wireVec (wireVec wireRoot)) (headerArray (headerArray rootWord))
      (carries v k small n fit) := by
  rw [carries,ite_eq_right many]
  exact wire_array (wire_roots fit) _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
