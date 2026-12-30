module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimePacking

@[expose] public section
/-! Evaluate all eight pointer additions in the vectorize
wrapper and the reconstruction in imp_fastcall. The separately
extracted ordinary call also preserves the closure. -/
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

namespace Fast
variable (s : Node) (deep : Bool) (work : Effect) (a b u v : V)

theorem fast_call (ok : work [s.closure] a = some (unit,b)) :
    apply deep (app deep) work (words s u v) a = some (unit,b) := by
  let p := app deep
  let vm := innerVM deep p work
  let xs := Code.external p (words s u v) a
  let m := Code.before vm p 1 xs ()
  have e : Code.invoke vm p 2 xs () =
      Code.resume 0 4 ((work [s.closure] a).map (fun z => (z.1,m.write p.locals.length z.2))) := by
    cases deep <;> rfl
  rw [ok] at e
  refine invoke_eq ⟨2,?_⟩
  rw [Code.mutate,e]
  cases deep <;> rfl

theorem direct_call (ok : work [s.closure] a = some (unit,b)) :
    apply deep (direct deep) work [s.closure] a = some (unit,b) := by
  let p := direct deep
  let vm := innerVM deep p work
  let xs := Code.external p [s.closure] a
  let m := Code.before vm p 0 xs ()
  have e : Code.invoke vm p 1 xs () =
      Code.resume 0 2 ((work [s.closure] a).map (fun z => (z.1,m.write p.locals.length z.2))) := by
    cases deep <;> rfl
  rw [ok] at e
  refine invoke_eq ⟨1,?_⟩
  rw [Code.mutate,e]
  cases deep <;> rfl

def outerVM : VM :=
  let slot := (outer deep).locals.length
  ⟨globals,fun id xs m =>
    match id,xs with
    | 759,[c] | 898,[c] => (store u v c).map (·,m)
    | 741,[.vector n get,.word i] => if i < n then some (get i,m) else none
    | 760,_ | 899,_ => callAt slot (apply deep (direct deep) work) xs m
    | 761,_ | 900,_ => callAt slot (apply deep (app deep) work) xs m
    | _,_ => none⟩

def vectorize : Effect := invoke (outerVM deep work u v) (outer deep)

theorem vectorize_eq (ok : work [s.closure] a = some (unit,b)) :
    vectorize deep work u v [.empty,s.closure] a = some (unit,b) := by
  let p := outer deep
  let vm := outerVM deep work u v
  let xs := Code.external p [.empty,s.closure] a
  let m := Code.before vm p 10 xs ()
  have e : Code.invoke vm p 11 xs () =
      Code.resume 0 14 ((apply deep (app deep) work (words s (.pair u .empty) (.pair v .empty)) a).map
        (fun z => (z.1,m.write p.locals.length z.2))) := by cases deep <;> rfl
  rw [fast_call _ _ _ _ _ _ _ ok] at e
  refine invoke_eq ⟨11,?_⟩
  rw [Code.mutate,e]
  cases deep <;> rfl

end Fast

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
