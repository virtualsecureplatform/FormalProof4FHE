module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildCapture
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildReadPlan
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeNew

@[expose] public section
/-! Normal calls in the Goldilocks Plan::try_new specialization.
A mutable iterator yields a single address in its original allocation.
The Rust closure and twiddle initializer write back through their borrows. -/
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

namespace NewPlan
open ConcreteNTTInitializedRootConstruction (construct)
open ConcreteNTTInitializedSearch (word)
open ConcreteNTTDiv64Initialization (mulMod)
open ConcreteNTTGoldPlan (Plan assemble)

abbrev Mem := Locals Unit Unit

def plain : Action
  | 902,[d] => build d
  | 467,[.word n] => some (.flag (Root.powerTest n))
  | 903,[q] => Gate.check q
  | 434,[.data 1 f] => some (f 0)
  | 904,[.word 0,x,.word n] => some (.vector n (fun _ => x))
  | 905,[v] => some v
  | 906,[.word 0] => some (zeroes 0)
  | 907,[.ptr i] => some (.ptr i)
  | 910,[.data 0 f] => do
    let .ptr j := f 0 | none
    let .word n := f 1 | none
    let .word start := f 2 | none
    pure (.iter n (fun i => .subptr j [i]) start)
  | 911,[x] => some x
  | 733,[x,d] => rem x d
  | 914,[d,x,k] => exp d x k
  | 916,[.word n] => if n = 0 then none else some (.word n.log2)
  | 917,[.word n] => some (.word (count n))
  | 918,[r,f] => mapped r f
  | 919,[x] => collect x
  | _,_ => none

def closure (m : Mem) (i : ℕ) : Option (V × Mem) := do
  let v := m.slots i
  let .ptr dst := v.field 0 | none
  (Capture.invoke (v.field 1) (v.field 2) (m.slots dst)).map fun z =>
    (z.1,m.write dst z.2)

def subrange (m : Mem) (j : ℕ) (r : V) : Option (V × Mem) := do
  let .vector n _ := m.slots j | none
  let .word start := r.field 0 | none
  if start ≤ n then some (triple (.ptr j) (.word n) (.word start),m) else none

def next (m : Mem) (j : ℕ) : Option (V × Mem) := do
  let .iter n f i := m.slots j | none
  if i < n then
    some (.present (f i),m.write j (.iter n f (i+1)))
  else some (.absent,m)

def init (m : Mem) (q : V) (n a b : ℕ) : Option (V × Mem) :=
  (Twiddle.generate q n (m.slots a) (m.slots b)).map fun v =>
    (.absent,(m.write a (v.field 0)).write b (v.field 1))

def calls : Calls Unit Unit := fun id xs m =>
  match id,xs with
  | 909,[.ptr j,r] => subrange m j r
  | 912,[.ptr j] => next m j
  | 913,[q,.word n,.ptr a,.ptr b] => init m q n a b
  | _,_ => if id = Machine.fnMut then
      match xs with
      | [.ptr i,_] => closure m i
      | _ => none
    else (plain id xs).map (·,m)

def vm : VM := ⟨number,calls⟩
def p := Code.primeNew

def raw (n : ℕ) := (run vm p [.word n,modulus]).map observed
def attempt (n : ℕ) := (raw n).bind Read.decode

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
