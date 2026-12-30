module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsField
public import FormalProof4FHE.HasteBoots.HayateSwitchFieldArray
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeLane
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeRun
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameColumns

@[expose] public section
/-! The two inner callbacks of the verifier's final range check.
All six bounds checks use the base slice of the extension element.
The column index comes from the actual sorted set. -/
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

namespace Lanes
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}

abbrev Word (p : Plan K) := p.Col → Goldilocks

inductive Data (p : Plan K) where
  | scalar (x : K)
  | base (x : Goldilocks)
  | value (xs : List K)
  | coords (xs : List Goldilocks)
  | code (f : Word p)
  | index (i : p.Col)
  | indices (ids : List p.Col)
  | pairs (ys : List (p.Col × K))
  | plan (enc : Encoder p)

abbrev V (p : Plan K) := Cell (Data p)

def baseSlice (x : K) : V p :=
  .vector 6 fun i =>
    if h : i < 6 then .custom (.base (coordinate x ⟨i,h⟩)) else .empty

def primitive (op : Words.FieldOps) (id : ℕ) (xs : List (V p)) : Option (V p) :=
  match id,xs with
  | 66,[.custom (.scalar x)] => FieldArray.view (baseSlice x)
  | 368,[.custom (.code code),.custom (.index i)] => some (.custom (.base (code i)))
  | 369,[.custom (.base x),.custom (.base y)] => some (.flag (op.equal x y))
  | _,_ => none

def project (p : Plan K) (d : ℕ) (x : K) : Option Goldilocks := do
  let .custom (.base v) ← Code.evaluate (Code.plain (primitive (p := p) Words.fieldSource)) Code.laneCoordinate 3
    [.pair (.word d) .empty,.pair (.custom (.scalar x)) .empty] | none
  return v

def equal (code : Word p) (d : ℕ) (x : p.Col × K) : Option Bool := do
  let .flag b ← Code.evaluate (Code.plain (primitive Words.fieldSource)) Code.laneEqual 5
    [.pair (.custom (.code code)) (.word d),
      .pair (.pair (.custom (.index x.1)) (.custom (.scalar x.2))) .empty] | none
  return b

theorem project_eq (p : Plan K) (d : Fin 6) (x : K) :
    project p d x = some (coordinate x d) := by
  rw [project,Words.fieldSource_eq]
  fin_cases d <;> rfl

theorem equal_eq (code : Word p) (d : Fin 6) (x : p.Col × K) :
    equal code d x = some (decide (code x.1 = coordinate x.2 d)) := by
  rw [equal,Words.fieldSource_eq]
  fin_cases d <;> rfl

theorem coords_eq (p : Plan K) (d : Fin 6) (xs : List K) :
    xs.mapM (project p d) = some (xs.map fun x => coordinate x d) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons,project_eq,ih]

theorem all_eq (code : Word p) (d : Fin 6) (xs : List (p.Col × K)) :
    xs.allM (equal code d) = some (xs.all fun x => decide (code x.1 = coordinate x.2 d)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.allM_cons,equal_eq,List.all_cons]
    cases decide (code x.1 = coordinate x.2 d) <;> simp [ih]

end Lanes

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
