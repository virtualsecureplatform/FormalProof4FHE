module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameVectors

@[expose] public section
/-! Typed values of the projected verifier. Field vectors and
nested points use actual lengths and array indexing. Abstract values
represent immutable setup and prepared data, the transcript cursor,
equality weights, authenticated columns, and residuals. The six stage
indices identify the corresponding types in the fixed public setup. -/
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

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


abbrev P (a : Setup) (j : Fin 6) := plan (E := K) liveRoots a j

inductive Atom (a : Setup) where
  | scalar (x : K)
  | digest (x : Digest)
  | opening (op : Sparse)
  | code (j : Fin 6)
  | tape
  | rows (d : ℕ) (γ : Fin d → K)
  | weights (n : ℕ) (w : Fin n → K)
  | index (j : Fin 6) (ids : (P a j).Draws)
  | coeff (j : Fin 6) (ids : (P a j).Draws) (β : (P a j).Coeff ids)
  | residual (j : Fin 6) (r : Residual Goldilocks (P a j))

abbrev Slot (a : Setup) := Cell (Atom a)
abbrev Engine (a : Setup) := Service (Atom a) Cursor

def scalar (x : K) : Slot a := .custom (.scalar x)
def tape : Slot a := .custom .tape

def elem : Slot a → K
  | .custom (.scalar x) => x
  | _ => 0

def elements (x : Slot a) : List K := collect elem x

def vector (v : List K) : Slice (Atom a) := ofList scalar v
def fields (v : List Sextic) : Slice (Atom a) := ofList (scalar ∘ value) v

def pair (x : Sextic × Sextic) (i : ℕ) : Slot a :=
  if i = 0 then scalar (value x.1) else scalar (value x.2)

def coords (γ : Fin d → K) : Slice (Atom a) := vector (List.ofFn γ)

def points (z : (P a j).Points) : Slice (Atom a) :=
  ofList (fun pt => (coords pt).cell) (List.ofFn z)

def planSlots (a : Setup) (j : Fin 6) : ℕ → Slot a
  | 1 => .word (P a j).n
  | 4 => .custom (.code j)
  | _ => .empty

def stageAt (a : Setup) (j : Fin 6) : Layer (Atom a) :=
  ⟨(P a j).k,2^(P a j).d,(P a j).t,(P a j).count,planSlots a j⟩

def stageKey (v : Slot a) : Option (Fin 6) :=
  match (v.field 0).field 4 with
  | .custom (.code i) => some i
  | _ => none

theorem key (j : Fin 6) : stageKey (stageAt a j).cell = some j := rfl

theorem elements_vector (xs : List K) : elements (vector (a := a) xs).cell = xs := by
  rw [elements,vector,collect_ofList]
  exact List.map_id xs

theorem elements_fields (xs : List Sextic) :
    elements (fields (a := a) xs).cell = xs.map value := by
  rw [elements,fields,collect_ofList]
  rfl

theorem elements_pair (x : Sextic × Sextic) :
    elements (.vector 2 (pair (a := a) x)) = [value x.1,value x.2] := by
  simp only [elements,collect,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem elements_coords (γ : Fin d → K) :
    elements (coords (a := a) γ).cell = List.ofFn γ :=
  elements_vector _

theorem coord_at (z : (P a j).Points) (l : Fin (P a j).t) :
    (points z).get l = (coords (z l)).cell :=
  ofList_get (fun pt => (coords pt).cell) _ (by simp)

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
