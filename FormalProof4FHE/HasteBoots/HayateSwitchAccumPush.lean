module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffOps
public import FormalProof4FHE.HasteBoots.HayateSwitchBinaryPower
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeAccumulate
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitWindow
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedWeights

@[expose] public section
/-! Calls shared by the residual update. The first closure emits
a pair of tensor factors. The second pushes a geometric term into
the captured power list, denoted by the auxiliary state. -/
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

namespace Accum
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}


abbrev Powers := List (Power Goldilocks K)
abbrev TermsOf (p : Plan K) := List (Tensor p.m K)

inductive Data (p : Plan K) where
  | base (x : Goldilocks)
  | ext (x : K)
  | layout (enc : Encoder p)
  | point (x : Fin p.m → K)
  | factors (f : Fin p.m → Bool → K)

abbrev V (p : Plan K) := Cell (Data p)
abbrev Entry (p : Plan K) := Code.Entry (Data p) Powers
abbrev State (p : Plan K) := Locals (Data p) Powers

def base (x : Goldilocks) : V p := .custom (.base x)
def ext (x : K) : V p := .custom (.ext x)

def view (enc : Encoder p) : V p :=
  .data 0 fun
    | 0 => .word p.k
    | 1 => .word p.n
    | 2 => base enc.g
    | 3 => .data 1 fun i => if i = 0 then .word (enc.width+1) else .empty
    | 4 => .custom (.layout enc)
    | _ => .empty

def factorsCall (op : Arithmetic.Coeff.Ops) : ℕ → List (V p) → Option (V p)
  | 74,[] => some (ext op.one)
  | 162,[.custom (.ext x),.custom (.ext y)] => some (ext (op.sub x y))
  | _,_ => none

def factors (p : Plan K) (x : K) : Option (Bool → K) := do
  let .vector 2 f ← Code.evaluate (Code.plain (factorsCall (p := p) Arithmetic.Coeff.source)) Code.factors 3
    [.absent,.pair (ext x) .empty] | none
  let .custom (.ext a) := f 0 | none
  let .custom (.ext b) := f 1 | none
  some (fun high => if high then b else a)

theorem factors_eq (p : Plan K) (x : K) : factors p x = some (low x) := by
  rw [factors,Arithmetic.Coeff.source_eq]
  rfl

def power (x : Goldilocks) (n : ℕ) : Option (V p) := do
  let .custom y ← Binary.power x n | none
  some (base y)

theorem power_eq (x : Goldilocks) (n : ℕ) :
    power (p := p) x n = some (base (x^n)) := by
  rw [power,Binary.power_eq]
  rfl

def receiver := Code.powers.locals.length

theorem receiver_fresh : Code.appendPower.locals.length < receiver := by decide +kernel

def pushPower (pair : V p) (m : State p) : Option (V p × State p) := do
  let .custom (.base x) := pair.field 0 | none
  let .custom (.ext y) := pair.field 1 | none
  some (.empty,{ m with state := m.state ++ [⟨x,y⟩] })

def pushCalls : Calls (Data p) Powers := fun id xs m =>
  match id,xs with
  | 153,[.custom (.base x),.word i] => (power x i).map (·,m)
  | 354,[.ptr k,pair] => if k = receiver then pushPower pair m else none
  | _,_ => none

def pushVM (p : Plan K) : Machine (Data p) Powers := ⟨Code.sexticGlobal,pushCalls⟩

def cap (enc : Encoder p) : V p := .pair (.ptr receiver) (view enc)

def append (v : V p) (i : ℕ) (c : K) (us : Powers) :=
  (Code.eval (pushVM p) Code.appendPower 3 [v,.pair (.word i) (ext c)] us).map Prod.snd

attribute [local irreducible] power

theorem append_eq (enc : Encoder p) (i : ℕ) (x : K) (us : Powers) :
    append (cap enc) i x us = some (us ++ [⟨enc.g^i,x⟩]) := by
  let xs := [cap enc,.pair (.word i) (ext x)]
  let m := Code.before (pushVM p) Code.appendPower 0 xs us
  have step : Code.invoke (pushVM p) Code.appendPower 1 xs us =
      Code.resume 7 2 ((power enc.g i).map (·,m)) := rfl
  unfold append Code.eval
  rw [Code.invoke_add _ _ 1 2,step,power_eq]
  rfl

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
