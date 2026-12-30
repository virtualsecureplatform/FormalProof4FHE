module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeMemory
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeDepth
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeBreadth
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeScalarLoop

@[expose] public section
/-! Contracts for slice splitting, grouping, zipping and iteration.
All iterators retain the actual end, including truncation at the
shorter argument of zip and any dropped tail of chunks_exact_mut. -/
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

/-- Mutable slices name positions in the borrowed buffer. Shared
twiddle slices hold the words themselves. -/
def span (b n : ℕ) : V := .vector n fun i => .word (b+i)
def table (n : ℕ) (w : Row) : V := .vector n fun i => Scalar.item (w i)

def suffix (n : ℕ) (get : ℕ → V) : V → Option V
  | .word k => if k ≤ n then some (.vector (n-k) fun i => get (k+i)) else none
  | _ => none

def group (w n : ℕ) (get : ℕ → V) : V :=
  .pair (.vector (n/w) (fun i => .vector w fun j => get (w*i+j)))
    (.vector (n%w) fun i => get (w*(n/w)+i))

def base (get : ℕ → V) : ℕ :=
  match get 0 with
  | .word b => b
  | _ => 0

def groupMut (old w n : ℕ) (b : ℕ) : V :=
  .pair (.vector (n/w) fun i => .word (b + old*(w*i)))
    (.vector (n%w) fun i => .word (b + old*(w*(n/w)+i)))

def pointer (slot w : ℕ) (b : ℕ) : V :=
  .subptr slot (match w with
    | 1 => [b]
    | 4 => lane b
    | _ => [b/8])

def pairUp (n k : ℕ) (l r : ℕ → V) (i : ℕ := 0) : V :=
  .iter (min n k) (fun j => .pair (l j) (r j)) i

def pairMut (slot w n k : ℕ) (l r : ℕ → V) : V :=
  pairUp n k (fun i => pointer slot w (base l+w*i)) (fun i => pointer slot w (base r+w*i))

def slices (slot : ℕ) : Action
  | 580,[.vector n _] => some (.word n)
  | 662,[.vector n get,k] => suffix n get (k.field 0)
  | 663,[.vector n get,.word k] =>
    if k = 0 then none else some (.iter (n/k) (fun i => span (base get+k*i) k) 0)
  | 664,[.iter n get 0,.vector k take] => some (pairUp n k get take)
  | 665,[x] | 669,[x] | 851,[x] | 957,[x] | 960,[x] => some x
  | 667,[.vector n get,.word k] =>
    if k ≤ n then some (.pair (span (base get) k) (span (base get+k) (n-k))) else none
  | 668,[.vector n get,.vector k take] => some (pairMut slot 1 n k get take)
  | 849,[.vector n get] => some (groupMut 1 4 n (base get))
  | 850,[.vector n get,.vector k take] => some (pairMut slot 4 n k get take)
  | 939,[.vector n get] => some (group 2 n get)
  | 940,[.vector n get] => some (groupMut 4 2 n (base get))
  | 946,[.vector n get] => some (group 4 n get)
  | 956,[.vector n get,.vector k take] | 959,[.vector n get,.vector k take] =>
    some (pairUp n k (fun i => pointer slot 8 (base get+8*i)) take)
  | id,xs => operations id xs

def steps (slot : ℕ) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 666,[.ptr k] | 670,[.ptr k] | 852,[.ptr k] | 958,[.ptr k] | 961,[.ptr k] => moveNext m k
  | _,_ => (slices slot id xs).map (·,m)

def breadthVM (p : Body) : VM := ⟨globals,steps p.locals.length⟩

def depthVM (p : Body) (bottom recur : Effect) : VM :=
  let slot := p.locals.length
  ⟨globals,fun id xs m => match id with
    | 710 | 856 => callAt slot bottom xs m
    | 623 | 624 => callAt slot recur xs m
    | _ => steps slot id xs m⟩

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
