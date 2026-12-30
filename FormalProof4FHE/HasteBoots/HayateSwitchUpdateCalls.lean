module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideSpecial
public import FormalProof4FHE.HasteBoots.HayateSwitchAccumPowers

@[expose] public section
/-! A borrowed Residual is the external state of the add frame. The
callee can write only through the receiver or a live projection into
its terms or powers. The append callback reborrows the power field. -/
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

namespace Update


abbrev R (p : Plan K) := Residual Goldilocks p
abbrev Frame (p : Plan K) := Code.Entry (Data p) (R p)
abbrev Mem (p : Plan K) := Locals (Data p) (R p)
abbrev Ans (p : Plan K) := Option (V p × Mem p)

def owner := Code.add.locals.length

theorem owner_slot : owner = 76 := rfl

def tsAt (i : ℕ) : V p := .subptr owner [2,i]
def usAt (i : ℕ) : V p := .subptr owner [3,i]

def change (m : Mem p) (r : R p) : Ans p := some (.empty,{m with state := r})

def scaleTerm (x : K) (t : Tensor p.m K) := {t with scale := t.scale * x}
def scalePower (x : K) (u : Power Goldilocks K) := {u with scale := u.scale * x}

def scale (mulAssign : K → K → K) (m : Mem p) (path : List ℕ) (x : K) : Ans p :=
  let r := m.state
  match path with
  | [1] => change m {r with scale := mulAssign r.scale x}
  | [2,i,0] =>
    if i < r.terms.length then
      change m {r with terms := r.terms.modify i (fun t => {t with scale := mulAssign t.scale x})}
    else none
  | [3,i,1] =>
    if i < r.powers.length then
      change m {r with powers := r.powers.modify i (fun u => {u with scale := mulAssign u.scale x})}
    else none
  | _ => none

def mapPoint (z : Fin p.m → K) : Option (V p) :=
  if ∀ i : Fin p.m, (factors p (z i)).isSome then
    some (.custom (.factors fun i => (factors p (z i)).getD (fun _ => 0)))
  else none

theorem mapPoint_eq (z : Fin p.m → K) :
    mapPoint (p := p) z = some (.custom (.factors fun i => low (z i))) := by
  simp [mapPoint,factors_eq]

def pushTerm (m : Mem p) (v : V p) : Ans p := do
  let .custom (.ext x) := v.field 0 | none
  let .custom (.factors f) := v.field 1 | none
  change m {m.state with terms := m.state.terms ++ [⟨x,f⟩]}

def pushPowers (m : Mem p) (claims plan coeff closure : V p) : Ans p := do
  let .subptr k [3] := closure.field 0 | none
  if k = owner then
    let us ← generate claims plan coeff (.pair (.ptr receiver) (closure.field 1)) m.state.powers
    change m {m.state with powers := us}
  else none

def calls (mulAssign : K → K → K) : Calls (Data p) (R p) := fun id xs m =>
  match id,xs with
  | 111,[.subptr k path,.custom (.ext x)] => if k = owner then scale mulAssign m path x else none
  | 137,[.subptr k [2]] =>
    if k = owner then some (.iter m.state.terms.length tsAt 0,m) else none
  | 141,[.subptr k [3]] =>
    if k = owner then some (.iter m.state.powers.length usAt 0,m) else none
  | 138,[.ptr k] | 143,[.ptr k] | 49,[.ptr k] => moveNext m k
  | 43,[x] | 47,[x] | 20,[x] | 142,[x] | 145,[x] => some (x,m)
  | 44,[.vector n f] => some (.iter n f 0,m)
  | 139,[.vector n f,r] => (index n f r).map (·,m)
  | 140,[.iter n f 0,.vector k g] => some (.iter (min n k) (combine f g) 0,m)
  | 144,[.custom (.point z),_] => (mapPoint (p := p) z).map (·,m)
  | 147,[.subptr k [2],v] => if k = owner then pushTerm m v else none
  | 146,[claims,plan,coeff,closure] => pushPowers m claims plan coeff closure
  | _,_ => none

def vm (p : Plan K) : Machine (Data p) (R p) :=
  ⟨Code.sexticGlobal,calls (· * ·)⟩

def sourceVM (p : Plan K) : Machine (Data p) (R p) :=
  ⟨Code.sexticGlobal,calls Arithmetic.timesAssign⟩

theorem sourceVM_eq (p : Plan K) : sourceVM p = vm p := by
  rw [sourceVM,Arithmetic.timesAssign_eq]
  rfl

abbrev Path {p : Plan K} (e : Frame p) := Code.Path (vm p) Code.add e

def frame (s : Input p) (r : R p) (pc : ℕ) (extra : Live (Data p) := []) : Frame p :=
  ⟨pc,[(1,.ptr owner),(2,s.claims),(3,view s.enc),(4,s.coeffs)] ++ extra,r⟩

def args (s : Input p) : List (V p) := [.ptr owner,s.claims,view s.enc,s.coeffs]

def tensors (s : Input p) (r : R p) (i : ℕ) :=
  frame s r 7 [(13,.iter r.terms.length tsAt i)]

def points (s : Input p) (r : R p) (i : ℕ) :=
  frame s r 27 [(35,.iter p.t s.sampled i)]

def powers (s : Input p) (r : R p) (i : ℕ) :=
  frame s r 36 [(55,.iter r.powers.length usAt i)]

end Update

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
