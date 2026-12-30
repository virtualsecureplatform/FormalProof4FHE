module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideSpecial
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishChunks

@[expose] public section
/-! Services used by the extracted consuming finish body. Mutable slice operations modify their actual destination. -/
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

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


def access (m : Mem) (s i : ℕ) : Ans := do
  let .vector n _ := m.slots s | none
  if i < n then some (ptr s i,m) else none

def pairAt (f : ℕ → V) (i : ℕ) : V := .pair (.word i) (f i)
def zip (f g : ℕ → V) (i : ℕ) : V := .pair (f i) (g i)

def calls (mul mulAssign : K → K → K) : Calls Data Unit := fun id args m =>
  match id,args with
  | 108,[v] => some (v.field 0,m)
  | 109,[.ptr s] | 126,[.ptr s] => iterate m s
  | 110,[.ptr s] | 114,[.ptr s] | 121,[.ptr s] | 125,[.ptr s] | 79,[.ptr s]
  | 130,[.ptr s] | 133,[.ptr s] => moveNext m s
  | 111,[.subptr s [i],.custom (.ext y)] => update m s i (fun x => mulAssign x y)
  | 132,[.subptr s [i],.custom (.ext y)] => update m s i (· + y)
  | 76,[] => some (ext 0,m)
  | 10,[.vector n _] => some (.word n,m)
  | 112,[.custom (.ext x),.word n] => some (arr n (fun _ => x),m)
  | 113,[.vector n f] | 115,[.vector n f] | 123,[.vector n f] => some (.iter n f 0,m)
  | 81,[.ptr s,.word i] => access m s i
  | 116,[.iter n f 0] => some (.iter n (pairAt f) 0,m)
  | 117,[x] | 118,[x] | 122,[x] | 124,[x] | 128,[x] | 131,[x] => some (x,m)
  | 119,[.custom (.powers us),.word 256] => some (.custom (.chunks (chunks us)),m)
  | 120,[.custom (.chunks cs),cap] => (collect cap cs).map (·,m)
  | 78,[r] => do
    let .word 0 := r.field 0 | none
    let .word n := r.field 1 | none
    some (.iter n Cell.word 0,m)
  | 127,[.iter n f 0,.vector k g] | 129,[.iter n f 0,.vector k g] =>
    some (.iter (min n k) (zip f g) 0,m)
  | 50,[.vector n f,.word i] => if i < n then some (f i,m) else none
  | 80,[.custom (.ext x),.custom (.ext y)] => some (ext (mul x y),m)
  | _,_ => none

def vm : Machine Data Unit :=
  ⟨Code.sexticGlobal,calls (· * ·) (· * ·)⟩

def sourceVM : Machine Data Unit :=
  ⟨Code.sexticGlobal,calls Arithmetic.times Arithmetic.timesAssign⟩

theorem sourceVM_eq : sourceVM = vm := by
  rw [sourceVM,Arithmetic.times_eq,Arithmetic.timesAssign_eq]
  rfl

abbrev Path := Code.Path vm Code.finish

def scale (x : K) (f : Fn) (i j : ℕ) := if j < i then f j*x else f j
def plus (f g : Fn) (i j : ℕ) := if j < i then f j+g j else f j

theorem scale_eq (x : K) (f : Fn) (i : ℕ) (h : i < n) (m : Mem)
    (dst : m.slots 2 = arr n (scale x f i)) :
    update m 2 i (· * x) = some (.empty,m.write 2 (arr n (scale x f (i+1)))) := by
  refine update_eq m dst h _ ?_ fun j _ ne => ?_
  · simp [scale]
  · simp only [scale,show j < i+1 ↔ j < i by omega]

theorem plus_eq (f g : Fn) (i : ℕ) (h : i < n) (m : Mem)
    (dst : m.slots 2 = arr n (plus f g i)) :
    update m 2 i (· + g i) = some (.empty,m.write 2 (arr n (plus f g (i+1)))) := by
  refine update_eq m dst h _ ?_ fun j _ ne => ?_
  · simp [plus]
  · simp only [plus,show j < i+1 ↔ j < i by omega]

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
