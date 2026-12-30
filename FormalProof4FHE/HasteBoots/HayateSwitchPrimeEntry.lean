module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeVectorize

@[expose] public section
/-! The two AVX2 wrappers construct the concrete closure passed
to pulp. Evaluate the matching vectorize implementation all the way
through the inner return and back to the caller. -/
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

namespace Node
open NativeGoldNtt (stage breadth depthFirst)
variable (s : Node) (r : ℕ) (x : Row)

variable (wide : Bool)

def entry (recursive : Bool) := if recursive then Code.fourDepthEntry else Code.fourBreadthEntry

def entryVM (recursive : Bool) (work : Effect) : VM :=
  let p := entry recursive
  ⟨globals,fun id xs m =>
    match id,xs with
    | 680,[v] => (refOp 680 [v]).map (·,m)
    | 709,[receiver,closure] | 875,[receiver,closure] =>
      if id = (if recursive then 709 else 875) then
        callAt p.locals.length (Fast.vectorize recursive work .empty .empty) [receiver,closure] m
      else none
    | _,_ => none⟩

def wrap (recursive : Bool) (work : Effect) : Effect :=
  if wide then invoke (entryVM recursive work) (entry recursive) else work

theorem vectorize (recursive : Bool) (work : Effect) (a b : V)
    (ok : work [s.closure] a = some (unit,b)) :
    wrap true recursive work (s.args true) a = some (unit,b) := by
  let vm := entryVM recursive work
  let p := entry recursive
  let m := Code.before vm p 1 (Code.external p (s.args true) a) ()
  have c : m.slots 12 = s.closure := by
    cases recursive <;>
      refine congrArg (Cell.data (X := Data) 0) ?_ <;>
      funext i <;> rcases i with _|_|_|_|_|_|_|i <;> rfl
  have e : Code.invoke vm p 2 (Code.external p (s.args true) a) () =
      Code.resume 8 4 ((Fast.vectorize recursive work .empty .empty [.empty,m.slots 12] a).map
        (fun r => (r.1,m.write p.locals.length r.2))) :=
    by cases recursive <;> rfl
  rw [c,Fast.vectorize_eq _ _ _ _ _ _ _ ok] at e
  refine invoke_eq ⟨2,?_⟩
  change Code.observe vm p (Code.invoke vm p 2 (Code.external p (s.args true) a) ()) = _
  rw [e]
  cases recursive <;> rfl

theorem wrap_eq (recursive : Bool) (work : Effect) (a b : V)
    (ok : work (s.params wide) a = some (unit,b)) :
    wrap wide recursive work (s.args wide) a = some (unit,b) := by
  cases wide
  · exact ok
  · exact s.vectorize recursive work a b ok

def bottom : Effect := wrap wide false (breadthCall wide)

theorem bottom_eq (h : s.Valid) :
    bottom wide (s.args wide) (s.buffer x wide) =
      some (s.output wide (s.breadthRow s.log x)) :=
  s.wrap_eq wide false _ _ _ (s.breadth_eq x wide h)

def recursiveKind (child : Effect) : Loop :=
  if wide then .four (bottom wide) child s.depth s.half else .single (bottom wide) child s.depth s.half

def body := if wide then Code.fourDepth else Code.plainDepth
def machine (child : Effect) := depthVM (body wide) (bottom wide) child
def inner (child : Effect) : Effect := invoke (machine wide child) (body wide)

def descend : ℕ → Effect
  | 0 => fun _ _ => none
  | k+1 => wrap wide true (inner wide (descend k))

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
