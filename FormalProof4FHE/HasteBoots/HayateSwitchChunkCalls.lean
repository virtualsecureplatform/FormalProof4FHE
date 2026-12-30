module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffOps
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeShrink
public import FormalProof4FHE.HasteBoots.HayateSwitchExpandOuter

@[expose] public section
/-! The parallel row-fold callback borrows one disjoint output chunk.
Every zip is bounded by both inputs. The mutable slice is modeled by
the external buffer, indexed relative to the start of the chunk. -/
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

namespace Chunk
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


abbrev Fn := ℕ → K
abbrev V := Cell K

structure Buffer where
  len : ℕ
  get : Fn

abbrev Frame := Code.Entry K Buffer
abbrev Mem := Locals K Buffer

def owner := Code.foldRow.locals.length

def arr (n : ℕ) (f : Fn) : V := .vector n (fun i => .custom (f i))

def atPtr (i : ℕ) : V := .subptr owner [i]

def add (a : Buffer) (i : ℕ) (y : K) (assign : K → K → K := (· + ·)) : Buffer :=
  ⟨a.len,fun j => if j = i then assign (a.get i) y else a.get j⟩

def suffix (n : ℕ) (f : ℕ → V) (v : V) : Option V := do
  let .word i := v.field 0 | none
  if i ≤ n then some (.vector (n-i) fun j => f (i+j)) else none

def row (k : ℕ) (f : ℕ → V) (i : ℕ) : V := .vector k fun j => f (i*k+j)

def zip (f g : ℕ → V) (i : ℕ) : V := .pair (f i) (g i)

def calls (op : Arithmetic.Coeff.Ops) : Calls K Buffer := fun id xs m =>
  match id,xs with
  | 20,[x] | 148,[x] | 362,[x] | 128,[x] => some (x,m)
  | 142,[.vector n f] => some (.iter n f 0,m)
  | 58,[.vector n f,.word k] =>
    if k = 0 then none else some (.iter (n/k) (row k f) 0,m)
  | 361,[.iter n f 0,.iter k g 0] | 364,[.iter n f 0,.vector k g] =>
    some (.iter (min n k) (zip f g) 0,m)
  | 363,[.ptr k] | 130,[.ptr k] => moveNext m k
  | 126,[.ptr k] => if k = owner then some (.iter m.state.len atPtr 0,m) else none
  | 139,[.vector n f,r] => (suffix n f r).map (·,m)
  | 80,[.custom x,.custom y] => some (.custom (op.mul x y),m)
  | 132,[.subptr k [i],.custom y] =>
    if k = owner ∧ i < m.state.len then some (.empty,{m with state := add m.state i y op.addAssign})
    else none
  | _,_ => none

def vm : Machine K Buffer :=
  ⟨Code.sexticGlobal,calls Arithmetic.Coeff.spec⟩

def sourceVM : Machine K Buffer :=
  ⟨Code.sexticGlobal,calls Arithmetic.Coeff.source⟩

theorem sourceVM_eq : sourceVM = vm := by
  rw [sourceVM,Arithmetic.Coeff.source_eq]
  rfl

abbrev Path := Code.Path vm Code.foldRow

structure Job where
  k : ℕ
  rows : ℕ
  idx : ℕ
  size : ℕ
  w : Fn
  src : Fn

namespace Job
variable (q : Job)

def start := q.idx*256

structure Fits (q : Job) : Prop where
  pos : 0 < q.k
  size : q.start + q.size ≤ q.k
  word : q.k < 2^64

def cap : V := .data 0 fun
  | 0 => .word 256
  | 1 => arr q.rows q.w
  | 2 => arr (q.rows*q.k) q.src
  | 3 => .word q.k
  | _ => .empty

def arg : V := .pair (.pair (.word q.idx) (.ptr owner)) .empty

def initial : Frame := ⟨0,[(1,q.cap),(2,q.arg)],⟨q.size,fun _ => 0⟩⟩

def item (r : ℕ) : V := .pair (.custom (q.w r)) (row q.k (fun j => .custom (q.src j)) r)

def atRow (r : ℕ) (v : Buffer) (pc : ℕ := 13) (extra : Live K := []) : Frame :=
  ⟨pc,[(5,.ptr owner),(6,.word q.start),(20,.iter q.rows q.item r)] ++ extra,v⟩

def pos (r i : ℕ) := r*q.k+(q.start+i)

def pair (r i : ℕ) : V := .pair (atPtr i) (.custom (q.src (q.pos r i)))

def atCol (r i : ℕ) (v : Buffer) (pc : ℕ := 27) (extra : Live K := []) : Frame :=
  q.atRow (r+1) v pc ([(25,.custom (q.w r)),(36,.iter q.size (q.pair r) i)] ++ extra)

def term (r i : ℕ) := q.w r * q.src (q.pos r i)

def total (r i : ℕ) := ∑ u ∈ range r, q.term u i

def partialSum (r j : ℕ) : Buffer :=
  ⟨q.size,fun i => if i < q.size then
    q.total (if i < j then r+1 else r) i else 0⟩

theorem add_eq (r i : ℕ) (lt : i < q.size) :
    add (q.partialSum r i) i (q.term r i) = q.partialSum r (i+1) := by
  unfold add partialSum
  congr 1
  funext j
  by_cases eq : j = i
  · subst j
    simp [total,lt,sum_range_succ]
  · simp [eq,show j < i+1 ↔ j < i by omega]

theorem advance (r : ℕ) : q.partialSum r q.size = q.partialSum (r+1) 0 := by
  unfold partialSum
  congr 1
  funext i
  by_cases lt : i < q.size <;> simp [lt]

theorem start_zero : q.partialSum 0 0 = ⟨q.size,fun _ => 0⟩ := by
  simp [partialSum,total]

end Job

end Chunk

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
