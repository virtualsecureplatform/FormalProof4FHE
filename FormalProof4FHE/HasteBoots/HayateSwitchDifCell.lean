module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsField
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeStored
public import FormalProof4FHE.HasteBoots.HayateSwitchDifNative
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDifCache

@[expose] public section
/-! Cells for the Goldilocks FFT extraction. A slice is an offset and
length in the current mutable buffer. Table handles retain their log
size, root and the exact raw twiddle array returned by the cache. -/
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
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)

inductive Data where
  | base (x : F)
  | table (d : ℕ) (w : F) (tw : List NativeFieldRepresentation.GoldWord)
  | slice (start count : ℕ)

abbrev V := Cell Data
abbrev Frame (α : Type) := Code.Entry Data α
abbrev Ops := ℕ → List V → Option V

def base (x : F) : V := .custom (.base x)
/-- Expected value in the loop invariant. The loader below passes
the stored array directly. -/
def twiddles (d : ℕ) (w : F) := (NativeGoldNtt.twiddles d (reprWord w)).map NativeGoldSolinas.raw
def table (d : ℕ) (w : F) : V := .custom (.table d w (twiddles d w))
def slice (start count : ℕ) : V := .custom (.slice start count)
def ok (v : V) : V := .data 0 fun j => if j = 0 then v else .empty
def triple (a b c : V) : V := .data 0 fun
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => .empty

def unbase : V → F
  | .custom (.base x) => x
  | _ => 0

def cells (v : Row) := fun i => base (v i)
def vec (n : ℕ) (v : Row) : V := .vector n (cells v)
def read (f : ℕ → V) : Row := fun i => unbase (f i)

theorem read_cells (v : Row) : read (cells v) = v := rfl

def globals (i : ℕ) : V := if i = 31 then .word 64 else .empty

/-- Only the five concrete Fn and FnMut sites in the auxiliary
extraction are rewritten. The checker verifies their impl IDs. -/
def resolve (p : Body) : Body :=
  {p with blocks := p.blocks.map fun b =>
    match b.exit with
    | .call ⟨dst,.trait t 0 name,args⟩ yes no =>
      let id := match p.decl,b.number,t with
        | 496,5,5 => some 519
        | 520,10,43 => some 536
        | 522,9,43 => some 542
        | 522,15,43 => some 545
        | 532,11,43 => some 517
        | _,_,_ => none
      match id with
      | some f => {b with exit := .call ⟨dst,.direct f name,args⟩ yes no}
      | none => b
    | _ => b}

def fieldCalls (op : Words.FieldOps) : Ops
  | 155,[] => some (base op.one)
  | 274,[] => some (base op.zero)
  | 511,[.custom (.base x),.custom (.base y)] => some (base (op.binary .plus x y))
  | 157,[.custom (.base x),.custom (.base y)] => some (base (op.binary .minus x y))
  | 448,[.custom (.base x),.custom (.base y)] => some (base (op.binary .times x y))
  | 369,[.custom (.base x),.custom (.base y)] => some (.flag (op.equal x y))
  | _,_ => none

def fields := fieldCalls Words.fieldModel

def sourceFields := fieldCalls Words.fieldSource

theorem sourceFields_eq : sourceFields = fields :=
  congrArg fieldCalls Words.fieldSource_eq

def loadTable (d : ℕ) : Option V :=
  (fetch {} d).map fun t => ok (.custom (.table d t.root.val t.plan.twiddle.toList))

def tableView (x : F) :=
  Code.evaluate (Code.plain fun _ _ => none) Code.planRoot 1 [.pair (base x) .empty]

theorem tableView_eq (x : F) : tableView x = some (base x) := rfl

def toLookup (load : ℕ → Option V) : Ops
  | 560,[.word d] => load d
  | 561,[.data 0 f] => some (.present (f 0))
  | 562,[.data 1 f] => some (ok (f 0))
  | 500,[v] => some v
  | 564,[.custom (.table _ x _)] => tableView x
  | _,_ => none

def query (load : ℕ → Option V) (cap args : V) : Option V := do
  let .data 1 f ← Code.evaluate (Code.plain (toLookup load)) Code.planLookup 8 [cap,args] | none
  pure (.present (.pair ((f 0).field 0) ((f 0).field 1)))

theorem query_eq (load : ℕ → Option V) (cap : V) (w : F)
    (h : load d = some (ok (table d w))) :
    query load cap (ok (.word d)) = some (.present (.pair (table d w) (base w))) := by
  let vm := Code.plain (toLookup load)
  let xs := [cap,ok (.word d)]
  let m := Code.before vm Code.planLookup 0 xs ()
  have start : Code.invoke vm Code.planLookup 1 xs () =
      Code.resume 7 2 ((load d).map (·,m)) := rfl
  rw [query,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 7,start,h]
  rfl

theorem query_live (lo : 4 ≤ d) (hi : d ≤ 19) (cap : V) :
    query loadTable cap (ok (.word d)) =
      some (.present (.pair (table d (generator (d+1))) (base (generator (d+1))))) := by
  apply query_eq
  obtain ⟨t,hit,built,w⟩ := fetched lo hi _ ConcreteNTTGoldCache.empty_valid
  have eq : WhirVirtualNTT.rootWord t built = reprWord (t.root.val : F) := by
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt (ConcreteNTTGoldTable.root_canonical _ _ built)).symm
  rw [loadTable,hit,Option.map_some,Prime.forward_table built,eq,w]
  rfl

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
