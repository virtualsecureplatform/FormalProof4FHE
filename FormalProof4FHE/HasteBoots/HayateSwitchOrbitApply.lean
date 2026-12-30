module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsField
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitWindow
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitIndex

@[expose] public section
/-! Projected Plan::apply. The window, shared callback, enumeration,
field operations and mutable accumulator have independent call rules. -/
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

namespace Orbit
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}


def enumerate (f : ℕ → V) (i : ℕ) : V := .pair (.word i) (f i)

def closure (cap arg : V) : Option V := do
  let .word i := arg.field 0 | none
  atValue (cap.field 0) i

def applyCalls (op : Words.FieldOps) (win : V → ℕ → Option V) : Calls Goldilocks Unit := fun id xs m =>
  if id = Machine.fnShared then
    match xs with
    | [cap,arg] => (closure cap arg).map (·,m)
    | _ => none
  else match id,xs with
  | 254,[v,.word i] => (win v i).map (·,m)
  | 255,[.vector n f] => some (.iter n f 0,m)
  | 256,[.iter n f 0] => some (.iter n (enumerate f) 0,m)
  | 257,[x] => some (x,m)
  | 258,[.ptr k] => moveNext m k
  | 446,[.flag b] => some (.word b.toNat,m)
  | 447,[.custom x,.custom y] => some (.custom (op.binary .times x y),m)
  | 415,[.ptr k,.custom y] => do
    let .custom x := m.slots k | none
    return (.empty,m.write k (.custom (op.write .plus x y)))
  | _,_ => none

def usingWindow (win : V → ℕ → Option V) : Machine Goldilocks Unit :=
  ⟨Code.sexticGlobal,applyCalls Words.fieldModel win⟩

abbrev vm := usingWindow window

def sourceVM : Machine Goldilocks Unit :=
  ⟨Code.sexticGlobal,applyCalls Words.fieldSource window⟩

theorem sourceVM_eq : sourceVM = vm := by
  rw [sourceVM,Words.fieldSource_eq]
  rfl

structure Work (p : Plan K) where
  enc : Encoder p
  f : p.Col → Goldilocks
  i : p.Col

namespace Work

variable (q : Work p)

def args := [view q.enc,.word q.i.val,.pair (vec q.f) .empty]

def initial : Code.Entry Goldilocks Unit :=
  ⟨0,[(1,view q.enc),(2,.word q.i.val),(3,.pair (vec q.f) .empty)],()⟩

def atWindow (v : V) : Code.Entry Goldilocks Unit :=
  ⟨2,[(1,view q.enc),(3,.pair (vec q.f) .empty),(7,v)],()⟩

def ready : Code.Entry Goldilocks Unit :=
  ⟨5,[(1,view q.enc),(3,.pair (vec q.f) .empty),(4,.word q.i.val),
    (5,vec (q.enc.a q.i)),(6,.flag true)],()⟩

def frame (pc u : ℕ) (x : Goldilocks) (xs : Live Goldilocks := []) :
    Code.Entry Goldilocks Unit :=
  ⟨pc,[(1,view q.enc),(3,.pair (vec q.f) .empty),(4,.word q.i.val),(6,.flag true),
    (10,.custom x),(19,.iter q.enc.width (enumerate (cells (q.enc.a q.i))) u)] ++ xs,()⟩

def loop (u : ℕ) (x : Goldilocks) := q.frame 12 u x

def next (u : ℕ) (x : Goldilocks) (v : V) :=
  q.frame 13 u x [(20,v)]

end Work

abbrev Path := Code.Path vm Code.applyRow

variable (q : Work p)

theorem window_path (win : V → ℕ → Option V) (v : V)
    (h : win (view q.enc) q.i = some v) :
    Code.Path (usingWindow win) Code.applyRow q.initial 1 (q.atWindow v) := by
  intro b
  let m := q.initial.before (usingWindow win) Code.applyRow b 0
  change Code.Entry.has _ (Code.resume 7 2 ((win (view q.enc) q.i.val).map (·,m)))
  rw [h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] window

theorem readWindow (ok : Fits q.enc) : Path q.initial 2 q.ready := by
  obtain ⟨v,hv,h0,h1,h2⟩ := window_eq ok q.i
  have first : Path q.initial 1 (q.atWindow v) := window_path q window v hv
  refine first.trans (k := 1) ?_
  intro b
  let m := (q.atWindow v).before vm Code.applyRow b 0
  change Code.Entry.has _ (vm.finish m (.bool (.move (.slot 11 579)) 5 6))
  rw [Machine.finish,show Bank.operand vm.globals m.slots (.move (.slot 11 579)) = .flag true from h2]
  exact ⟨rfl,rfl,rfl,rfl,h0,h1,h2,trivial⟩

theorem beginLoop : Path q.ready 6 (q.loop 0 (q.f q.i)) := by
  let e : Code.Entry Goldilocks Unit :=
    ⟨7,q.ready.live ++ [(10,.custom (q.f q.i))],()⟩
  have lookup : Path q.ready 1 e := by
    intro b
    let m := q.ready.before vm Code.applyRow b 0
    change Code.Entry.has _ (Code.resume 10 7 ((atValue (vec q.f) q.i).map (·,m)))
    rw [atValue_eq]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact lookup.trans (k := 5) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Orbit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
