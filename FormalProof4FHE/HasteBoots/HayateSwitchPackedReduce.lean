module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedProduct

@[expose] public section
/-! Execution of the two-word reduction and its caller. The final
addition and the two-register product both use their extracted bodies. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

attribute [local irreducible] plus minus maskAdd maskSub lt ge dup eps base modulus
attribute [local irreducible] select zip Simd.compare word bitAnd bitOr mul32 shr shl

def kernel (id : ℕ) (xs : List V) : Option V :=
  match id with
  | 548 => Code.evaluate (Code.plain basic) Code.avxReduce128 8 xs
  | 556 => ((basic id xs).bind pair).map fun z => .pair (.custom z.1) (.custom z.2)
  | _ => basic id xs

theorem kernel_product (a b : Reg) :
    kernel 556 [.custom a,.custom b,E,B] =
      some (.pair (.custom (lo a b)) (.custom (hi a b))) := by
  change (full a b).map (fun z => Cell.pair (.custom z.1) (.custom z.2)) = _
  rw [full_run]
  rfl

theorem kernel_reduce (a b : Reg) :
    kernel 548 [.custom a,.custom b,E] = some (.custom (zip reduceTwo a b)) := by
  let h := shr ∘ b
  let raw := zip minus a h
  let u := select maskSub raw (Simd.compare lt a h) raw (dup eps)
  let v := zip mul32 (zip bitAnd b (dup eps)) (dup eps)
  let vm := Code.plain basic
  let args : List V := [.custom a,.custom b,E]
  let m := Code.before vm Code.avxReduce128 6 args ()
  have last : Code.invoke vm Code.avxReduce128 7 args () =
      Code.resume 0 14 ((basic 507 [.custom u,.custom v,E]).map (·,m)) := by rfl
  rw [addition_run] at last
  change (Code.eval vm Code.avxReduce128 8 args ()).map Prod.fst = _
  rw [Code.eval,Code.invoke_add _ _ 7 1,last]
  change some (Cell.custom (zip addition u v)) = _
  apply congrArg (some ∘ Cell.custom)
  funext i
  simp only [u,v,raw,h,zip,select,Simd.compare,test_mask,dup,Function.comp_apply,
    reduceTwo,borrow]

def evaluate (id : ℕ) (xs : List V) : Option V :=
  match id with
  | 506 => Code.evaluate (Code.plain kernel) Code.avxMul 3 xs
  | 504 => Code.evaluate (Code.plain kernel) Code.avxReduce192 5 xs
  | _ => kernel id xs

theorem multiply_run (a b : Reg) :
    evaluate 506 [.custom a,.custom b,E,B] = some (.custom (zip times a b)) := by
  let vm := Code.plain kernel
  let args : List V := [.custom a,.custom b,E,B]
  let m := Code.before vm Code.avxMul 0 args ()
  have first : Code.invoke vm Code.avxMul 1 args () =
      Code.resume 7 2 ((kernel 556 args).map (·,m)) := by rfl
  rw [show kernel 556 args = _ from kernel_product a b] at first
  let x := (m.write 7 (.pair (.custom (lo a b)) (.custom (hi a b))))
  let e : Code.Entry Reg Unit := ⟨2,[],()⟩
  let v := e.before vm Code.avxMul x.slots 0
  have second : vm.run Code.avxMul (.atBlock 2 x) 1 = Code.resume 0 4
      ((kernel 548 [.custom (lo a b),.custom (hi a b),E]).map (·,v)) := by rfl
  rw [kernel_reduce] at second
  change (Code.eval vm Code.avxMul 3 args ()).map Prod.fst = _
  have ret : vm.run Code.avxMul (.atBlock 2 x) 2 =
      .returned (.custom (zip reduceTwo (lo a b) (hi a b))) () := by
    rw [show 2 = 1+1 from rfl,Machine.run_add,second]
    rfl
  have final : Code.invoke vm Code.avxMul 3 args () =
      .returned (.custom (zip times a b)) () := by
    rw [Code.invoke_add _ _ 1 2,first]
    have result : zip times a b = zip reduceTwo (lo a b) (hi a b) := by
      funext i
      simp only [zip,times,lo,hi]
    rw [result]
    exact ret
  exact (Option.map_eq_some_iff.mpr ⟨_,Code.eval_iff.mpr final,rfl⟩)

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
