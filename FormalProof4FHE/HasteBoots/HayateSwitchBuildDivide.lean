module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildJoin

@[expose] public section
/-! The four long-division steps, including eight nonzero guards.
A positive divisor makes every guard succeed. -/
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

open ConcreteNTTU256Division (step divide)

theorem divideWide_eq (x : Word) (d : Limb) (pos : 0 < d.val) :
    divideWide (digits x) (limb d) =
      some (.pair (digits (divide x d pos).1) (.word (divide x d pos).2.val)) := by
  obtain ⟨_ | k,fit⟩ := d
  · cases pos
  let d : Limb := ⟨k+1,fit⟩
  let vm := Code.plain advance
  let p := Code.wideDivide
  let xs := [digits x,limb d]
  let m0 := Code.args xs ()
  let r0 : Fin d.val := ⟨0,pos⟩
  let c1 := step d r0 x.x3
  let u0 := (Entry.mk 0 [] ()).before vm p m0.slots 0
  let m1 := u0.write 7 (.wide (x.x3.val+radix*r0.val))
  have h1 : Code.invoke vm p 1 xs () = .atBlock 2 m1 := by
    change Code.resume 7 2 ((join (limb x.x3) (.word (r0.val % radix))).map (·,u0)) = _
    rw [join_prior x.x3 d r0]
    rfl
  let c2 := step d c1.2 x.x2
  let u1 := (Entry.mk 2 [] ()).before vm p m1.slots 2
  let m2 := u1.write 21 (.wide (x.x2.val+radix*c1.2.val))
  have h2 : Code.invoke vm p 4 xs () = .atBlock 8 m2 := by
    rw [Code.invoke_add _ _ 1 3,h1]
    change Code.resume 21 8 ((join (limb x.x2) (.word (c1.2.val % radix))).map (·,u1)) = _
    rw [join_prior x.x2 d c1.2]
    rfl
  let c3 := step d c2.2 x.x1
  let u2 := (Entry.mk 8 [] ()).before vm p m2.slots 2
  let m3 := u2.write 35 (.wide (x.x1.val+radix*c2.2.val))
  have h3 : Code.invoke vm p 7 xs () = .atBlock 14 m3 := by
    rw [Code.invoke_add _ _ 4 3,h2]
    change Code.resume 35 14 ((join (limb x.x1) (.word (c2.2.val % radix))).map (·,u2)) = _
    rw [join_prior x.x1 d c2.2]
    rfl
  let c4 := step d c3.2 x.x0
  let u3 := (Entry.mk 14 [] ()).before vm p m3.slots 2
  let m4 := u3.write 49 (.wide (x.x0.val+radix*c3.2.val))
  have h4 : Code.invoke vm p 10 xs () = .atBlock 20 m4 := by
    rw [Code.invoke_add _ _ 7 3,h3]
    change Code.resume 49 20 ((join (limb x.x0) (.word (c3.2.val % radix))).map (·,u3)) = _
    rw [join_prior x.x0 d c3.2]
    rfl
  rw [divideWide,Code.evaluate,Code.eval,Code.invoke_add _ _ 10 3,h4]
  change some (window (divide x d pos).1 (divide x d pos).2.val) = _
  rw [window_eq _ _ ((divide x d pos).2.isLt.trans d.isLt)]

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
