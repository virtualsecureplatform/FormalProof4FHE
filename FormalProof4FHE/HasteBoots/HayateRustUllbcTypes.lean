module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRvalue

@[expose] public section
/-!
# Operand widths and metadata shapes at every assignment
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTypes

open HayateRustUllbc HayateRustSource
open HayateRustUllbcInput (usize)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i : Nat} {bb : BasicBlock} {st : Step}
def binTypes (t : Nat) (f : BinOp) (x y : Operand) : Bool :=
  let left := x.ty
  let right := y.ty
  let same := left == right
  let cmp := t == releaseLayout.boolean
  let w32 := releaseLayout.unsigned .u32
  let w64 := releaseLayout.unsigned .u64
  let w128 := releaseLayout.unsigned .u128
  match f with
  | .eq | .ne => cmp && same && (left == usize || left == w32 || left == w64)
  | .ge => cmp && same && (left == usize || left == w128)
  | .lt | .le | .gt => cmp && same && left == usize
  | .offset => false
  | .wrapMul => same && t == left && (left == usize || left == w128)
  | .wrapShr => t == usize && left == usize && right == w32
  | .wrapShl => t == left && right == usize && (left == usize || left == w64)
  | _ => same && left == usize && t == usize

def metadata : Operand → Bool
  | .lit .unit _ => true
  | .copy (.metadata _ t) => t == usize
  | _ => false

def supported (ty : Nat) : Value → Bool
  | .binary f x y => binTypes ty f x y
  | .cast (.scalar src dst) x =>
    x.ty == releaseLayout.unsigned src && ty == releaseLayout.unsigned dst
  | .cast .boolNot x => x.ty == releaseLayout.boolean && ty == releaseLayout.boolean
  | .cast (.rawPtr _ _) _ => false
  | .cast .u64ToI64 _ => false
  | .cast .boolToU64 x =>
    x.ty == releaseLayout.boolean && ty == releaseLayout.unsigned .u64
  | .cast (.transmute src dst) x => x.ty == src && ty == dst && boxPointer src dst
  | .cast (.unsize src _ _) x => x.ty == src
  | .ref _ _ md | .rawShared _ md => metadata md
  | .aggregate (.array _ n) xs => xs.length == n
  | .discriminant _ => ty == releaseLayout.isize
  | _ => true

def check : Step → Bool
  | .assign lhs rhs => supported lhs.ty rhs
  | _ => true

def valid (i : Nat) :=
  (sourceBody i).blocks.all (fun bb => bb.body.all check)

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 60000 in
theorem verified : (List.range count).all valid = true := by decide +kernel

theorem checked (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (mem : st ∈ bb.body) : check st = true :=
  List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top)) bb hit) st mem
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTypes
