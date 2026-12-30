module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeScalarProduct
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeGather

@[expose] public section
/-! Arithmetic calls shared by both breadth-first and depth-first
kernels. Reading a typed input is partial, so out-of-range values do
not silently stand for a reduced field element. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

def packed (x : Pack) : V := reg (bits x)

def decodeWord : V → Option Word
  | .word x => if h : x < goldilocksModulus then some ⟨x,h⟩ else none
  | _ => none

def decodePack : V → Option Pack
  | .custom (.quad x) =>
    if h : ∀ i, x i < goldilocksModulus then some fun i => ⟨x i,h i⟩ else none
  | _ => none

theorem decode_word (x : Word) : decodeWord (Scalar.item x) = some x := by
  simp [Scalar.item,decodeWord,x.isLt]

theorem decode_pack (x : Pack) : decodePack (packed x) = some x := by
  have h : ∀ i, bits x i < goldilocksModulus := fun i => (x i).isLt
  simp [packed,reg,decodePack,h]
  rfl

def scalarOp (f : Word → Word → Option V) (x y : V) : Option V := do
  f (← decodeWord x) (← decodeWord y)

def packedOp (f : Pack → Pack → Option V) (x y : V) : Option V := do
  f (← decodePack x) (← decodePack y)

theorem scalar_eq (f : Word → Word → Option V) (x y : Word) :
    scalarOp f (Scalar.item x) (Scalar.item y) = f x y := by
  simp [scalarOp,decode_word]

theorem packed_eq (f : Pack → Pack → Option V) (x y : Pack) :
    packedOp f (packed x) (packed y) = f x y := by
  simp [packedOp,decode_pack]

namespace Gather

def get2 : V → V → Option V
  | .word a,.word b => permute2 a b
  | _,_ => none

def get4 : V → V → V → V → Option V
  | .word a,.word b,.word c,.word d => permute1 (four a b c d)
  | _,_,_,_ => none

def interleave (p : Body) : V → V → Option V
  | .custom (.quad x),.custom (.quad y) => shuffle p x y
  | _,_ => none

end Gather

def operations : Action
  | 680,[s] => refOp 680 [s]
  | 711,[_,x,y] => scalarOp Scalar.times x y
  | 712,[_,x,y] => scalarOp Scalar.plus x y
  | 713,[_,x,y] => scalarOp Scalar.minus x y
  | 848,[s,x] => wrapping 848 [s,x]
  | 853,[v] | 854,[v] | 947,[v] | 950,[v] => some v
  | 857,[_,_,x,y] => packedOp times x y
  | 858,[_,_,x,y] => packedOp plus x y
  | 859,[_,_,x,y] => packedOp minus x y
  | 945,[_,v] => Gather.get2 (v.part 0) (v.part 1)
  | 948,[_,v] => Gather.interleave Code.interleave2 (v.part 0) (v.part 1)
  | 954,[_,v] => Gather.get4 (v.part 0) (v.part 1) (v.part 2) (v.part 3)
  | 955,[_,v] => Gather.interleave Code.interleave1 (v.part 0) (v.part 1)
  | _,_ => none

theorem packed_times (a b : V) (x y : Pack) :
    operations 857 [a,b,packed x,packed y] = some (packed (mul x y)) :=
  (packed_eq times x y).trans (times_return x y)

theorem packed_plus (a b : V) (x y : Pack) :
    operations 858 [a,b,packed x,packed y] = some (packed (add x y)) :=
  (packed_eq plus x y).trans (plus_return x y)

theorem packed_minus (a b : V) (x y : Pack) :
    operations 859 [a,b,packed x,packed y] = some (packed (sub x y)) :=
  (packed_eq minus x y).trans (minus_return x y)

theorem single_times (a : V) (x y : Word) :
    operations 711 [a,Scalar.item x,Scalar.item y] = some (Scalar.item (NativeGoldSolinas.mul x y)) :=
  (scalar_eq Scalar.times x y).trans (Scalar.times_eq x y)

theorem single_plus (a : V) (x y : Word) :
    operations 712 [a,Scalar.item x,Scalar.item y] = some (Scalar.item (NativeGoldSolinas.add x y)) :=
  (scalar_eq Scalar.plus x y).trans (Scalar.plus_eq x y)

theorem single_minus (a : V) (x y : Word) :
    operations 713 [a,Scalar.item x,Scalar.item y] = some (Scalar.item (NativeGoldSolinas.sub x y)) :=
  (scalar_eq Scalar.minus x y).trans (Scalar.minus_eq x y)

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
