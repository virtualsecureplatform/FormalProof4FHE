module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedReduce

@[expose] public section
/-! Link all five normal blocks of reduce192_8x. The third register
is shifted before the lazy subtraction. Canonicalization runs last. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 290000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

abbrev Tris := Reg × Reg × Reg

def get (x : Tris) (i : Lane) : Triple := (x.1 i,x.2.1 i,x.2.2 i)

def reduced (x : Tris) : Reg := fun i => reduceThree (get x i)

def inBlock (vm : Machine Reg Unit) (p : Body) (pc : ℕ) (x : Locals Reg Unit) (n : ℕ) :=
  (Code.Entry.mk pc [] ()).before vm p x.slots n

theorem shape (r : U → U) (s u : U → U → U) (v : U → U) (a b c : Reg) :
    (fun i => r (s (u (a i) (b i)) (v (c i)))) = r ∘ zip s (zip u a b) (v ∘ c) :=
  rfl

theorem form (a b c : Reg) :
    reduced (a,b,c) = canon ∘ zip subtraction (zip reduceTwo a b) (shl ∘ c) :=
  shape canon subtraction reduceTwo shl a b c

attribute [local irreducible] plus minus maskAdd maskSub lt ge dup eps base modulus
attribute [local irreducible] select zip Simd.compare word bitAnd bitOr mul32 shr shl
attribute [local irreducible] reduceTwo subtraction canon

theorem reduce_run (a b c : Reg) :
    evaluate 504 [.custom a,.custom b,.custom c,E,P] =
      some (.custom (reduced (a,b,c))) := by
  let p := Code.avxReduce192
  let vm := Code.plain kernel
  let args : List V := [.custom a,.custom b,.custom c,E,P]
  let m := Code.before vm p 0 args ()
  let x := zip reduceTwo a b
  let y := shl ∘ c
  let z := zip subtraction x y
  have first : Code.invoke vm p 1 args () = Code.resume 6 2
      ((kernel 548 [.custom a,.custom b,E]).map (·,m)) := by rfl
  rw [kernel_reduce] at first
  let m' := m.write 6 (.custom x)
  let u := inBlock vm p 2 m' 1
  have sub : vm.run p (.atBlock 2 m') 2 = Code.resume 12 6
      ((basic 550 [.custom x,.custom y,E]).map (·,u)) := by rfl
  rw [subtraction_run] at sub
  let u' := u.write 12 (.custom z)
  let v := inBlock vm p 6 u' 0
  have last : vm.run p (.atBlock 6 u') 1 = Code.resume 0 8
      ((basic 508 [.custom z,P,E]).map (·,v)) := by rfl
  rw [canon_run] at last
  have ret : vm.run p (.atBlock 6 u') 2 = .returned (.custom (canon ∘ z)) () := by
    rw [show 2 = 1+1 from rfl,Machine.run_add,last]
    rfl
  have end4 : vm.run p (.atBlock 2 m') 4 = .returned (.custom (canon ∘ z)) () := by
    rw [show 4 = 2+2 from rfl,Machine.run_add,sub]
    exact ret
  have result : Code.invoke vm p 5 args () = .returned (.custom (reduced (a,b,c))) () := by
    rewrite [Code.invoke_add _ _ 1 4,first,form]
    exact end4
  change (Code.eval vm p 5 args ()).map Prod.fst = _
  rewrite [Code.eval,result]
  rfl

theorem reduced_value {x : Tris} (i : Lane) (cap : amount (get x i) < 2^159) :
    goldValue (reduced x i) = (amount (get x i) : Goldilocks) :=
  reduceThree_value _ cap

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
