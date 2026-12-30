module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildArray
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildCollect

@[expose] public section
/-! Checked views for all primitive values stored in a plan. Read
exactly the vector length so unused cells cannot affect decoding. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

namespace Read

def nat : V → Option ℕ
  | .word n => some n
  | _ => none

def word : V → Option Limb
  | .word n => if h : n < radix then some ⟨n,h⟩ else none
  | _ => none

def double : V → Option Wide
  | .wide n => if h : n < radix^2 then some ⟨n,h⟩ else none
  | _ => none

def big (v : V) : Option Word := do
  pure ⟨← word (v.field 0),← word (v.field 1),← word (v.field 2),← word (v.field 3)⟩

def divider (v : V) : Option State := do
  pure ⟨← big (v.field 0),← double (v.field 1),← word (v.field 2)⟩

theorem word_eq (x : Limb) : word (limb x) = some x := by
  simp only [word,limb,dite_eq_left x.isLt]

theorem double_eq (x : Wide) : double (wide x) = some x := by
  simp only [double,wide,dite_eq_left x.isLt]

theorem big_eq (x : Word) : big (digits x) = some x := by
  change (do
    pure (Word.mk (← word (limb x.x0)) (← word (limb x.x1))
      (← word (limb x.x2)) (← word (limb x.x3)))) = _
  rw [word_eq,word_eq,word_eq,word_eq]
  rfl

theorem divider_eq (s : State) : divider (divisor s) = some s := by
  change (do
    pure (State.mk (← big (digits s.doubleReciprocal)) (← double (wide s.singleReciprocal))
      (← word (limb s.divisor)))) = _
  rw [big_eq,double_eq,word_eq]
  rfl

def all {α : Type} (read : V → Option α) : V → Option (Array α)
  | .vector n f => ((List.ofFn (fun i : Fin n => f i.val)).mapM read).map List.toArray
  | _ => none

theorem maps {α : Type} (read : V → Option α) (write : α → V)
    (inverse : ∀ a, read (write a) = some a) (xs : List α) :
    (xs.map write).mapM read = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.mapM_cons,inverse,ih]
    rfl

theorem vector_eq {α : Type} (read : V → Option α) (write : α → V)
    (inverse : ∀ a, read (write a) = some a) (xs : Array α) :
    all read (vector (xs.toList.map write)) = some xs := by
  have h (vs : List V) :
      List.ofFn (fun i : Fin vs.length => vs[i.val]?.getD .empty) = vs := by
    refine Eq.trans ?_ (List.ofFn_get vs)
    congr 1
    funext i
    rw [List.getElem?_eq_getElem i.isLt,Option.getD_some]
    rfl
  rw [vector,all,h,maps _ _ inverse,Option.map_some,Array.toArray_toList]

theorem indices_eq (xs : Array ℕ) : all nat (indices xs) = some xs :=
  vector_eq nat Cell.word (fun _ => rfl) xs

theorem array_eq (xs : Array Limb) : all word (array xs) = some xs := by
  have h : List.ofFn (fun i : Fin xs.size => limb (xs[i.val]?.getD 0)) = xs.toList.map limb := by
    rw [← List.ofFn_get xs.toList,List.map_ofFn]
    congr 1
    funext i
    rw [Array.getElem?_eq_getElem i.isLt,Option.getD_some]
    rfl
  rw [array,all,h,maps _ _ word_eq,Option.map_some,Array.toArray_toList]

end Read

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
