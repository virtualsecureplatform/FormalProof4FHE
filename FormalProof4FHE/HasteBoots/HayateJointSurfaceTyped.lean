module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceStorage
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessage

@[expose] public section
/-! A typed projected proof can be stored at the corresponding root declaration without losing any input, including malformed vectors and noncanonical words. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustAccepted (Surface)
open HayateRustRepresentation (Carrier Encoder)
open HayateRustUllbcHeap (Datum)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

variable {α : Type} {c : Carrier}

namespace Records

def Object (c : Carrier) : Surface → Type
  | .direct16 => VirtualGkrProof c
  | .batch16 => BatchedVirtualGkrProof c
  | .nand17 => PrefixVirtualGkrProof c
  | .wired17 => WiredPrefixVirtualGkrProof c

def encoder (e : HayateRustRepresentation.Encoding α c) : (s : Surface) → Encoder α (Object c s)
  | .direct16 => VirtualGkrProof.encode e
  | .batch16 => BatchedVirtualGkrProof.encode e
  | .nand17 => PrefixVirtualGkrProof.encode e
  | .wired17 => WiredPrefixVirtualGkrProof.encode e

variable {e : HayateRustRepresentation.Encoding α c} (writes : HayateRustUllbcWriter.Fields e) (s : Surface)

def writer : (s : Surface) → HayateRustUllbcWriter.Writer (encoder e s)
  | .direct16 => VirtualGkrProof.memory writes
  | .batch16 => BatchedVirtualGkrProof.memory writes
  | .nand17 => PrefixVirtualGkrProof.memory writes
  | .wired17 => WiredPrefixVirtualGkrProof.memory writes

def declaration : Surface → ℕ
  | .direct16 => 6
  | .batch16 => 12
  | .nand17 => 13
  | .wired17 => 15

def payload (v : Value α) :=
  match (writer writes s).put v with
  | .data id none xs => if id = declaration s then xs else []
  | _ => []

theorem stored (p : Object c s) :
    (writer writes s).value p =
      Datum.data (declaration s) none (payload writes s ((encoder e s).emit p)) := by
  cases s <;> rfl

theorem faithful : Function.Injective (fun p => payload writes s ((encoder e s).emit p)) := by
  intro x y eq
  apply ((writer writes s).same x y).mp
  rw [stored,stored]
  exact congrArg (Datum.data (declaration s) none) eq

end Records

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
