module
public import FormalProof4FHE.HasteBoots.HayateSwitchDotSum
public import FormalProof4FHE.HasteBoots.HayateSwitchWideFinish
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath

@[expose] public section
/-! Release services for goldilocks_ext6_dot_scalar. An iterator
consumes the actual start and end of the current tile. Each callback
executes its own extracted frame with a fresh local bank. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace Dot
open Source.Code (Entry Path Total)

theorem read_pack (s : Buffer) : read (pack s) = s := by
  apply read_eq <;> intro i <;> fin_cases i <;> rfl

theorem read_row (a : Sextic) : unpackRow (row a) = a := by
  apply unpack_eq
  intro i
  fin_cases i <;> rfl

def iter (i n : ℕ) : V := .iter n (fun _ => .empty) i

def globals (k : ℕ) : V := if k = 133 then .word (2^20) else .empty

def service (init : Option Buffer) (step : Buffer → Sextic → Sextic → Option Buffer)
    (finish : Buffer → Option Sextic) (plus : V → V → Option V)
    (id : ℕ) (xs : List V) (m : Locals Unit Unit) : Option (V × Locals Unit Unit) := do
  match id,xs with
  | 322,[.vector n _] => pure (.word n,m)
  | 323,[.word n,.word k] => pure (.word (min n k),m)
  | 198,[] => pure (gold Words.source.zero.val,m)
  | 434,[] => pure (pack (← init),m)
  | 78,[x] =>
    let .word i := x.field 0 | none
    let .word n := x.field 1 | none
    pure (iter i n,m)
  | 79,[.ptr p] =>
    let .iter n _ i := m.slots p | none
    if i < n then pure (.present (.word i),m.write p (iter (i+1) n))
    else pure (.absent,m)
  | 437,[.ptr p,x,y] =>
    let t ← step (read (m.slots p)) (unpackRow x) (unpackRow y)
    pure (.absent,m.write p (pack t))
  | 435,[s] => pure (row (← finish (read s)),m)
  | 436,[x,y] => pure (← plus x y,m)
  | _,_ => none

def vm : Machine Unit Unit :=
  ⟨globals,service (some empty) (fun s a b => some (mac s a b))
    (fun s => some (output s)) sumRows⟩

abbrev body := Code.goldScalar
abbrev Rows := ℕ → Sextic

def list (n : ℕ) (a : Rows) : V := .vector n (fun i => row (a i))

structure Task where
  n : ℕ
  m : ℕ
  a : Rows
  b : Rows

namespace Task
variable (t : Task)

def limit := min t.n t.m

def args := [list t.n t.a,list t.m t.b]

def base : Live Unit := [(1,list t.n t.a),(2,list t.m t.b),(3,.word t.limit)]

def outer (start : ℕ) (acc : V) : Entry Unit Unit :=
  ⟨9,(8,acc)::(10,.word start)::t.base,()⟩

def inner (start last i : ℕ) (acc : V) (s : Buffer) : Entry Unit Unit :=
  ⟨18,(14,.word last)::(18,pack s)::(23,iter i last)::(t.outer start acc).live,()⟩

def initialRow : V := .vector 6 (fun _ => gold 0)

theorem enter :
    (t.outer 0 initialRow).has (Code.invoke vm body 5 t.args ()) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Task

end Dot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
