module
public import FormalProof4FHE.HasteBoots.HayateFirstSource

@[expose] public section
/-!
# Terminal messages on the parent and completed GKR children

The declaration is on the parent. The GKR terminal vector belongs
to the completed child, while the per-gate evaluations belong to the
parent. The two roles share some labels on the direct path.
-/
namespace FormalProof4FHE.HasteBoots.HayateTerminalMessages

open NativePrefixCodec (Codec product)
open HayateHistory (Page frames)
open HayatePayload (Stream parent atSlot get found)
open HayateTerminalAnswers (Row Column Group Answers row rows group groups Each)
open HayateReadRows (Plan)
open HayateStageOrder (shared direct)
open HayateLocations (Version)
open HayateFirstSource (count ids table pos)
open WhirProofBytes (Vec)
open HayateMessageBytes (tuple)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {A : Type} {r : ℕ}

def Posted (xs : Stream) (name : String) (i : ℕ) (c : Codec A) (test : A → Prop) :=
  ∃ x, get xs name i c id = some x ∧ test x

theorem exact_bytes (xs : Stream) (name : String) (i : ℕ) (c : Codec A) (test : A → Prop) :
    Posted xs name i c test ↔ ∃ x, atSlot xs name i = some (c.encode x) ∧ test x := by
  simp [Posted,found]

theorem unique {xs : Stream} {name : String} {i : ℕ} {c : Codec A} {x y : A}
    (h : atSlot xs name i = some (c.encode x)) (e : atSlot xs name i = some (c.encode y)) :
    x = y :=
  Option.some.inj (((found xs name i c id x).mpr ⟨x,h,rfl⟩).symm.trans
    ((found xs name i c id y).mpr ⟨y,e,rfl⟩))

/-- Rotation and switching are the first and third completed children. -/
def finished (z : Page) (lift : Bool) :=
  (((z.events.filterMap Sum.getRight?)[if lift then 0 else 2]?).map frames).getD []

def digits (lift : Bool) := if lift then 16 else 13
def start (lift : Bool) (k : ℕ) := if lift then 0 else k

def directProduct (lift : Bool) (z : Page) (v : Answers) :=
  Posted (parent z) "packed relation terminal values" (if lift then 0 else 1) rows fun values =>
    Each (2*digits lift+1) values fun i =>
      v (start lift 1+i%2) (i/2) 0

def batchedProduct (lift : Bool) (ver : Version) (k : ℕ) (z : Page) (v : Answers) :=
  let name := if lift then
      if ver = .fused then "HasteBoots fused Role-0 shared-key hadamard evals v16"
      else "HasteBoots v17 fused Role-0 shared-key hadamard evals"
    else "HasteBoots fused Role-2 shared-key product evals v16"
  Posted (parent z) name 0 (product group groups) fun data =>
    (Each (digits lift) data.1 fun j col =>
      Each (shared k) col (v (start lift k+1) j)) ∧
    Each k data.2 fun g block =>
      Each (digits lift+1) block fun j col =>
        Each (shared k) col (v (start lift k) ((digits lift+1)*g+j))

def input (ver : Version) (k : ℕ) (z : Page) (v : Answers) :=
  if direct ver k then
    Posted (parent z) "canonical key-switch virtual input digit evals v16" 0 rows fun a =>
      Each 13 a fun j => v 0 j 0
  else
    Posted (parent z) "HasteBoots fused Role-2 virtual input digit evals v16" 0 group fun a =>
      Each k a fun g block => Each 13 block fun j => v g j 0

def directLookup (p : Plan r) (lift : Bool) (z : Page) (v : Answers) :=
  Posted (finished z lift) "Mult-GKR terminal sources v1" 0 rows fun a =>
    Each (count lift) a fun i =>
      v (start lift 1+2) (pos p (ids lift) (table lift i)) 0

def stackedLookup (lift : Bool) (k : ℕ) (z : Page) (v : Answers) :=
  let name := if lift then "HasteBoots fused Role-0 GKR per-gate evals v17-ro"
    else "HasteBoots fused Role-2 GKR per-gate evals v16"
  (Posted (finished z lift) "Mult-GKR terminal sources v1" 0 rows fun a =>
    Each (count lift) a fun _ w => w.val.length = 8) ∧
  Posted (parent z) name 0 group fun a =>
    Each k a fun g block => Each (count lift) block fun j =>
      v (start lift k+2) (count lift*g+j) 0

def fused (k : ℕ) (z : Page) (v : Answers) :=
  ∀ g : Fin k, let i := 3+5*g.val
    (Posted (parent z) "virtual-cmux accumulator terminal values v16" g.val
      (product rows (tuple row 2)) fun data =>
        Each 14 data.1 (v i 0) ∧ ∀ j, v (i+1) 0 j.val (data.2 j)) ∧
    Posted (parent z) "virtual-cmux monomial terminal values v16" g.val
      (product row (product rows rows)) fun data =>
        v (i+2) 0 0 data.1 ∧ (Each 8 data.2.1 fun j => v (i+3) j 0) ∧
          Each 8 data.2.2 fun j => v (i+4) j 0

def prefixed (k : ℕ) (z : Page) (v : Answers) :=
  Posted (parent z) "HasteBoots prefix-acc fused monomial values v17" 0
    (product group (product group group)) fun data =>
      (Each k data.1 fun g col => Each 10 col (v 3 g)) ∧
      (Each k data.2.1 fun g block => Each 8 block fun j => v 4 (8*g+j) 0) ∧
      Each k data.2.2 fun g block => Each 8 block fun j => v 5 (8*g+j) 0

def Checks (p : Plan r) (ver : Version) (k : ℕ) (lift : Bool) (z : Page) (v : Answers) :=
  (if direct ver k then directProduct lift z v ∧ directLookup p lift z v
    else batchedProduct lift ver k z v ∧ stackedLookup lift k z v) ∧
    if lift then
      if ver = .fused then fused k z v else prefixed k z v
    else input ver k z v

end
end FormalProof4FHE.HasteBoots.HayateTerminalMessages
