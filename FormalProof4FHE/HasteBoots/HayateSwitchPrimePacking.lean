module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeBreadth
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeVectorize

@[expose] public section
/-! Storage contract for pulp's fast call. The extraction
checks the 48-byte closure, the 64-byte Pad union and the six active
word positions. Reconstruction never interprets the padding. -/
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

namespace Fast

def pieces (l r : ℕ → V) (m n d h : ℕ) (u v : V) : List V :=
  [.vector 0 l,.word m,.vector 0 r,.word n,.word d,.word h,u,v]

/-- A thin pointer retains the original addressing function. Its
length is transported separately. The final two cells are opaque. -/
def store (u v : V) (c : V) : Option V := do
  let .vector m l := c.field 1 | none
  let .vector n r := c.field 4 | none
  let .word d := c.field 5 | none
  let .word h := c.field 6 | none
  return .vector 8 (fun i => (pieces l r m n d h (.pair u .empty) (.pair v .empty))[i]?.getD .empty)

def restore (a : V) : Option V := do
  let .vector 0 l := a.part 0 | none
  let .word m := a.part 1 | none
  let .vector 0 r := a.part 2 | none
  let .word n := a.part 3 | none
  let .word d := a.part 4 | none
  let .word h := a.part 5 | none
  let fields := [token,Cell.vector m l,unit,unit,Cell.vector n r,.word d,.word h]
  return .data 0 fun j => fields[j]?.getD .empty

def words (s : Node) (u v : V) :=
  pieces (fun i => .word (s.base+i)) (fun i => Scalar.item (wordAt s.tw i)) s.n s.tw.length
    s.depth s.half u v

def array (xs : List V) : V := .vector 8 fun i => xs[i]?.getD .empty

theorem store_eq (s : Node) (u v : V) :
    store u v s.closure = some (array (words s (.pair u .empty) (.pair v .empty))) := rfl

theorem restore_eq (s : Node) (u v : V) :
    restore (array (words s u v)) = some s.closure := rfl

theorem ignores_tail (a b : V) (h : ∀ i, i < 6 → a.part i = b.part i) :
    restore a = restore b := by
  unfold restore
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide)]

def app (deep : Bool) := if deep then Code.fastDepth else Code.fastBreadth
def direct (deep : Bool) := if deep then Code.directDepth else Code.directBreadth
def outer (deep : Bool) := if deep then Code.packDepth else Code.packBreadth

def innerVM (deep : Bool) (p : Body) (work : Effect) : VM :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 818,[_] | 925,[_] =>
      if id = (if deep then 818 else 925) then callAt p.locals.length work xs m else none
    | 819,[a] | 926,[a] =>
      if id = (if deep then 819 else 926) then (restore a).map (·,m) else none
    | _,_ => none⟩

def apply (deep : Bool) (p : Body) (work : Effect) : Effect := invoke (innerVM deep p work) p

end Fast

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
