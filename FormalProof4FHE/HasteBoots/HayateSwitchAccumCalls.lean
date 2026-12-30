module
public import FormalProof4FHE.HasteBoots.HayateSwitchAccumInput

@[expose] public section
/-! Slice and closure calls of Claims::powers. The same projected
window is used by the encoder and by the residual accumulator. -/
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


def convert : Orbit.V → V p
  | .custom x => base x
  | _ => .empty

def row (i n : ℕ) (f : ℕ → Orbit.V) (unit : Bool) : V p :=
  .data 0 fun
    | 0 => .word i
    | 1 => .vector n (convert ∘ f)
    | 2 => .flag unit
    | _ => .empty

def adapt (x : Orbit.V) : Option (V p) := do
  let .word i := x.field 0 | none
  let .vector n get := x.field 1 | none
  let .flag b := x.field 2 | none
  some (row i n get b)

def win (v : V p) (i : ℕ) : Option (V p) := do
  let .custom (.layout enc) := v.field 4 | none
  let r ← Orbit.window (Orbit.view enc) i
  adapt r

def window (enc : Encoder p) (i : p.Col) : V p :=
  row i enc.width (Orbit.cells (enc.a i)) true

attribute [local irreducible] Orbit.window

theorem win_eq {enc : Encoder p} (ok : Orbit.Fits enc) (i : p.Col) :
    win (view enc) i = some (window enc i) := by
  obtain ⟨v,hv,h0,h1,h2⟩ := Orbit.window_eq ok i
  change (Orbit.window (Orbit.view enc) i).bind adapt = _
  rw [hv,Option.bind_some,adapt,h0,h1,h2]
  rfl

def suffix (n : ℕ) (f : ℕ → V p) (l : ℕ) : Option (V p) :=
  if l ≤ n then some (.vector (n-l) (fun i => f (l+i))) else none

def index (n : ℕ) (f : ℕ → V p) (r : V p) : Option (V p) := do
  let .word l := r.field 0 | none
  suffix n f l

def combine (f g : ℕ → V p) (i : ℕ) : V p := .pair (f i) (g i)

def enumerate (f : ℕ → V p) (i : ℕ) : V p := .pair (.word i) (f i)

def dispatch (m : State p) (k : ℕ) (arg : V p) : Option (V p × State p) := do
  let .word i := arg.field 0 | none
  let .custom (.ext x) := arg.field 1 | none
  let us ← append (m.slots k) i x m.state
  some (.empty,{m with state := us})

def calls (op : Arithmetic.Coeff.Ops) (windowCall : V p → ℕ → Option (V p)) : Calls (Data p) Powers := fun id xs m =>
  if id = Machine.fnMut then
    match xs with
    | [.ptr k,arg] => dispatch m k arg
    | _ => none
  else match id,xs with
  | 33,[x] | 252,[x] | 257,[x] => some (x,m)
  | 169,[.vector n f] | 255,[.vector n f] => some (.iter n f 0,m)
  | 170,[.vector n _] => some (.word n,m)
  | 139,[.vector n f,r] => (index n f r).map (·,m)
  | 171,[.iter n f 0,.vector k g] => some (.iter (min n k) (combine f g) 0,m)
  | 253,[.ptr k] | 258,[.ptr k] => moveNext m k
  | 254,[v,.word i] => (windowCall v i).map (·,m)
  | 256,[.iter n f 0] => some (.iter n (enumerate f) 0,m)
  | 159,[.custom (.ext x),.custom (.base y)] => some (ext (op.scale x y),m)
  | _,_ => none

def withWindow (call : V p → ℕ → Option (V p)) : Machine (Data p) Powers :=
  ⟨Code.sexticGlobal,calls Arithmetic.Coeff.spec call⟩

abbrev vm (p : Plan K) := withWindow (p := p) win

def sourceVM (p : Plan K) : Machine (Data p) Powers :=
  ⟨Code.sexticGlobal,calls Arithmetic.Coeff.source win⟩

theorem sourceVM_eq (p : Plan K) : sourceVM p = vm p := by
  rw [sourceVM,Arithmetic.Coeff.source_eq]
  rfl

abbrev Path {p : Plan K} (e : Entry p) := Code.Path (vm p) Code.powers e

def Input.atLoop (s : Input p) (i : ℕ) (us : Powers) (pc : ℕ := 10)
    (extra : Live (Data p) := []) : Entry p :=
  ⟨pc,[(2,view s.enc),(4,cap s.enc),(18,.iter s.S.card s.zipped i)] ++ extra,us⟩

def Input.initial (s : Input p) (us : Powers) : Entry p :=
  ⟨0,[(1,s.claims),(2,view s.enc),(3,s.coeffs),(4,cap s.enc)],us⟩

theorem begin_zip (s : Input p) (us : Powers) (lt : p.t+1 < 2^64) :
    Path (s.initial us) 7 (s.atLoop 0 us) := by
  let n := p.t+s.S.card+1
  let tail : V p := .vector s.S.card fun i => s.element (1+p.t+i)
  let e : Entry p := ⟨7,[(2,view s.enc),(4,cap s.enc),(7,.iter s.S.card s.col 0),(12,tail)],us⟩
  have start : Path (s.initial us) 4 e := by
    intro b
    let m := (s.initial us).before (vm p) Code.powers b 3
    change Code.Entry.has _ (Code.resume 12 7
      ((suffix n s.element ((1+p.t) % 2^64)).map (·,m)))
    rw [Nat.mod_eq_of_lt (by omega : 1+p.t < 2^64),suffix,ite_eq_left (show 1+p.t ≤ n by omega),
      show n-(1+p.t) = s.S.card by omega]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine start.trans (k := 3) fun _ => ⟨rfl,rfl,rfl,rfl,?_,trivial⟩
  change Cell.iter (min s.S.card s.S.card) s.zipped 0 = _
  rw [min_self]

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
