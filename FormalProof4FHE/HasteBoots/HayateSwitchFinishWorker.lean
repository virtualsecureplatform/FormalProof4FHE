module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffOps
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishBuffer

@[expose] public section
/-! Invariant for the two nested loops of the par_chunks map closure. -/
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

namespace Worker
variable (k : ℕ) (xs : List Pow) (i j : ℕ)


def calls (op : Arithmetic.Coeff.Ops) : Calls Data Unit := fun id args m =>
  match id,args with
  | 76,[] => some (ext op.zero,m)
  | 112,[.custom (.ext x),.word n] => some (arr n (fun _ => x),m)
  | 344,[.custom (.powers us)] => some (.iter us.length (powerAt us) 0,m)
  | 345,[.ptr s] | 110,[.ptr s] => moveNext m s
  | 109,[.ptr s] => iterate m s
  | 132,[.subptr s [j],.custom (.ext y)] => update m s j (fun x => op.addAssign x y)
  | 346,[.ptr s,.custom (.base y)] => do
    let .custom (.ext x) := m.slots s | none
    some (.empty,m.write s (ext (op.scaleAssign x y)))
  | _,_ => none

def vm : Machine Data Unit := ⟨Code.sexticGlobal,calls Arithmetic.Coeff.spec⟩
def sourceVM : Machine Data Unit := ⟨Code.sexticGlobal,calls Arithmetic.Coeff.source⟩

theorem sourceVM_eq : sourceVM = vm := by
  rw [sourceVM,Arithmetic.Coeff.source_eq]
  rfl

abbrev Path := Code.Path vm Code.partialSum
def cap : V := .data 0 (fun i => if i = 0 then .word k else .empty)
def arg : V := .data 0 (fun i => if i = 0 then powerList xs else .empty)

def u := xs[i]?.getD ⟨0,0⟩
def prior := geo (xs.take i)
def progress (t : ℕ) := prior xs i t + if t < j then (u xs i).value t else 0

theorem progress_zero : progress xs i 0 = prior xs i := by
  funext t
  simp [progress]

theorem progress_full (h : i < xs.length) :
    arr k (progress xs i k) = arr k (prior xs (i+1)) := by
  refine arr_congr fun j lt => ?_
  rw [progress,ite_eq_left lt,u,List.getElem?_eq_getElem h]
  unfold prior geo
  rw [List.take_succ_eq_append_getElem h,List.map_append,List.sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rfl

theorem recurrence :
    (u xs i).value j * algebraMap Goldilocks K (u xs i).x = (u xs i).value (j+1) := by
  rw [Power.value,Power.value,pow_succ,map_mul,mul_assoc]

theorem write (m : Mem) (dst : m.slots 4 = arr k (progress xs i j)) (lt : j < k) :
    update m 4 j (· + (u xs i).value j) =
      some (.empty,m.write 4 (arr k (progress xs i (j+1)))) := by
  refine update_eq m dst lt _ ?_ fun t _ ne => ?_
  · simp [progress]
  · simp only [progress,show t < j+1 ↔ t < j by omega]

def start : Frame := ⟨0,[(1,cap k),(2,arg xs)],()⟩
def outer (pc : ℕ := 9) (extra : Live Data := []) : Frame :=
  ⟨pc,[(4,arr k (prior xs i)),(9,.iter xs.length (powerAt xs) i)] ++ extra,()⟩
def inner (pc : ℕ := 15) (extra : Live Data := []) : Frame :=
  ⟨pc,[(4,arr k (progress xs i j)),(9,.iter xs.length (powerAt xs) (i+1)),
       (14,base (u xs i).x),(15,ext ((u xs i).value j)),(18,.iter k (ptr 4) j)] ++ extra,()⟩
def read : Frame :=
  ⟨16,[(4,arr k (progress xs i j)),(9,.iter xs.length (powerAt xs) (i+1)),
       (14,base (u xs i).x),(15,ext ((u xs i).value j)),(18,.iter k (ptr 4) (j+1)),
       (19,.present (ptr 4 j))],()⟩

end Worker

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
