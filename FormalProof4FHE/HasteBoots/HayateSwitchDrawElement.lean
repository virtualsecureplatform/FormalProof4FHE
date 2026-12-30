module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateSwitchFieldArray
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawWord

@[expose] public section
/-! Interpret from_base_fn by calling its captured callback once
per coordinate in ascending order. Reading a partial sextic never
supplies a field element. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Sampling
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)
open HayateTape (Word)
open NativeAtomicIndexLaw (blocks)
open CanonicalByteMask (decode)
variable {m n : ℕ}

def limbVM : Machine Data (List ℕ) :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 422,[.custom .iter] =>
      match m.state with
      | [] => some (.absent,m)
      | x::ys => some (.present (.word x),{m with state := ys})
    | 423,[.data 1 get] => some (get 0,m)
    | 424,[.word x] => some (.custom (.base (Words.make x)),m)
    | _,_ => none⟩

def limb (cap : Val) (j : ℕ) (xs : List ℕ) : Option (Goldilocks × List ℕ) := do
  let (.custom (.base x),ys) ← Code.eval limbVM Code.nextLimb 4
    [cap,.pair (.word j) .empty] xs | none
  return (x,ys)

def limbs (cap : Val) (xs : List ℕ) : Option ((Fin 6 → Goldilocks) × List ℕ) := do
  let (a,xs) ← limb cap 0 xs
  let (b,xs) ← limb cap 1 xs
  let (c,xs) ← limb cap 2 xs
  let (d,xs) ← limb cap 3 xs
  let (e,xs) ← limb cap 4 xs
  let (f,xs) ← limb cap 5 xs
  return (![a,b,c,d,e,f],xs)

def coefficients (x : Fin 6 → Goldilocks) : Val :=
  .vector 6 fun j => if h : j < 6 then .custom (.base (x ⟨j,h⟩)) else .empty

def arrayBuilder : FieldArray.Build Data (List ℕ) :=
  fun cap xs => (limbs cap xs).map fun (x,ys) => (coefficients x,ys)

def readArray (v : Val) : Fin 6 → Goldilocks := fun d =>
  match v.part d.val with
  | .custom (.base x) => x
  | _ => 0

theorem read_coefficients (x : Fin 6 → Goldilocks) : readArray (coefficients x) = x := by
  funext d
  fin_cases d <;> rfl

def fromBase (cap : Val) (xs : List ℕ) : Option (K × List ℕ) :=
  (FieldArray.generate arrayBuilder cap xs).map fun (v,ys) =>
    (HayateGoldSix.basis.equivFun.symm (readArray v),ys)

theorem fromBase_eq : fromBase = fun cap xs =>
    (limbs cap xs).map fun (x,ys) => (HayateGoldSix.basis.equivFun.symm x,ys) := by
  funext cap xs
  rw [fromBase,FieldArray.generate_eq,arrayBuilder]
  cases limbs cap xs with
  | none => rfl
  | some pair =>
    rcases pair with ⟨x,ys⟩
    simp only [Option.map_some,read_coefficients]

def elementVM : Machine Data (List ℕ) :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 295,[cap] =>
      (fromBase cap m.state).map fun (x,ys) => (.custom (.scalar x),{m with state := ys})
    | _,_ => none⟩

def element (i : ℕ) (xs : List ℕ) : Option (K × List ℕ) := do
  let (.custom (.scalar x),ys) ← Code.eval elementVM Code.makeElement 2
    [.pair (.custom .iter) .empty,.pair (.word i) .empty] xs | none
  return (x,ys)

theorem element_eq (i : ℕ) (xs : List ℕ) :
    element i xs = match xs with
      | a::b::c::d::e::f::ys =>
        some (HayateGoldSix.basis.equivFun.symm ![a,b,c,d,e,f],ys)
      | _ => none := by
  unfold element elementVM
  rw [fromBase_eq]
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_ => rfl

def many (i : ℕ) : ℕ → List ℕ → Option (List K)
  | 0,_ => some []
  | n+1,xs => do
    let (x,ys) ← element i xs
    let tail ← many (i+1) n ys
    return x::tail

end Sampling

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
