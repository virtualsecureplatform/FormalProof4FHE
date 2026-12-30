module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeFeature

@[expose] public section
/-! Execute the two Solinas entry shims with the zero depth
and half supplied by Rust. Only the twiddle slice and modulus fields
of Plan are observed on this path. -/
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

namespace Plan

def shim (wide : Bool) := if wide then Code.fwdFour else Code.fwdOne
def shimVM (wide : Bool) : VM :=
  let p := shim wide
  ⟨globals,fun id xs m =>
    match id with
    | 623 => callAt p.locals.length (Node.descend true 20) xs m
    | 624 => callAt p.locals.length (Node.descend false 20) xs m
    | _ => none⟩

def kernel (wide : Bool) : Effect := invoke (shimVM wide) (shim wide)

variable (s : Node) (x : Row) (wide : Bool)

def smallArgs : List V :=
  (if wide then [token] else []) ++
    [span s.base s.n,unit,unit,table s.tw.length (wordAt s.tw)]

theorem kernel_eq (h : s.Valid) (hd : s.depth = 0) (hh : s.half = 0) :
    kernel wide (smallArgs s wide) (s.buffer x wide) =
      some (s.output wide (s.depthRow x)) := by
  let p := shim wide
  let vm := shimVM wide
  let xs := Code.external p (smallArgs s wide) (s.buffer x wide)
  let m := Code.before vm p 0 xs ()
  have run := s.normal x wide h
  rw [Node.args,hd,hh] at run
  have e : Code.invoke vm p 1 xs () = Code.resume (if wide then 6 else 5) 2
      ((Node.descend wide 20 ((if wide then [token] else []) ++
        [span s.base s.n,unit,unit,table s.tw.length (wordAt s.tw),.word 0,.word 0])
        (s.buffer x wide)).map (fun r => (r.1,m.write p.locals.length r.2))) := by
    cases wide <;> rfl
  rw [run] at e
  refine invoke_eq ⟨1,?_⟩
  rw [Code.mutate,e]
  cases wide <;> rfl

def desc : V := .data 0 fun i =>
  if i = 3 then table s.tw.length (wordAt s.tw)
  else if i = 7 then .word goldilocksModulus else .empty

def access : Action
  | 580,[.vector n _] => some (.word n)
  | 583,[.vector n get] => some (.vector n get)
  | _,_ => none

def length (v : V) := Code.evaluate (plain access) Code.fwdCount 3 [v]
theorem length_eq : length (desc s) = some (.word s.tw.length) := rfl

def args : List V := [desc s,span s.base s.n]

def vm : VM :=
  let slot := Code.fwdPlan.locals.length
  ⟨globals,fun id xs m =>
    match id,xs with
    | 581,[v] => (length v).map (·,m)
    | 582,[] => (detect wide).map (·,m)
    | 589,_ => callAt slot (kernel true) xs m
    | 590,_ => callAt slot (kernel false) xs m
    | _,_ => (access id xs).map (·,m)⟩

def run : Effect := invoke (vm wide) Code.fwdPlan

end Plan

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
