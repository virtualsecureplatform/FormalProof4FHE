module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupRun
public import FormalProof4FHE.HasteBoots.HayateJointNoticeCost

@[expose] public section
/-! Translate the Rust schedule fields into the opening registry. Read table order, query counts, NTT presence and repeated commitments directly from the argument values. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open NativeRootMessage (Digest)
open WhirProofBytes (Vec)
open NativeUsizeMessage (Usize)
open NativeBatch.Engine (Context)
open HayateDeferredStages (Slot tables queries original ntt)
open HayateDeferredLayout (Source)
open HayateStageOrder (Same)
open HayateLocations (Version)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1024

variable {α β : Type} {n : ℕ} {p : HayateReadRows.Plan n} {b : Bool} {v : Version} {k : ℕ}

namespace Values
def elements : Value α → List (Value α)
  | .fields xs => xs
  | _ => []

def item (d : Digest) : Value α := .fields [digest d]
def roots (xs : List Digest) : Value α := .fields (xs.map item)
def points (p : HayateReadRows.Plan n) : Value α := roots (List.ofFn p.layout.commit)
def equal (rs : Value α) : Same := fun i j =>
  if i < rs.len then if j < rs.len then decide (rs.get i = rs.get j) else false else false

theorem item_injective : Function.Injective (item (α := α)) := by
  intro x y h
  simpa [item,digest_injective.eq_iff] using h

theorem roots_injective : Function.Injective (roots (α := α)) :=
  fun _ _ h => (List.map_injective_iff.mpr item_injective) (Value.fields.inj h)

theorem points_length (p : HayateReadRows.Plan n) :
    (points (α := α) p).len = p.count := by
  simp [points,roots,Value.len]

theorem points_get (i : Fin p.count) : (points (α := α) p).get i.val = item (p.layout.commit i) := by
  simp [points,roots,Value.get,i.isLt]

theorem points_equal (p : HayateReadRows.Plan n) :
    equal (points (α := α) p) = HayateStageView.equal p := by
  funext i j
  rw [equal,points_length,HayateStageView.equal]
  by_cases hi : i < p.count
  · by_cases hj : j < p.count
    · simp only [hi,hj,↓reduceIte,dite_true,points_get (p := p) ⟨i,hi⟩,
        points_get (p := p) ⟨j,hj⟩,item_injective.eq_iff]
    simp [hi,hj]
  simp [hi]

def optional : Option Usize → Value α
  | none => .variant 0 []
  | some x => .variant 1 [word x]

def matrix (a : HayateDeferredBytes.Matrix) : Value α :=
  .fields [.word 8,.fields ((List.ofFn a).map word)]

def matrices (x : HayateDeferredBytes.Pair) : Value α := .fields [matrix x.1,matrix x.2]

def stage (u : Source p) (i : Slot u) : Value α :=
  .fields [.fields ((tables u i).map word),vec (vec matrices) (queries u i),
    vec (vec (vec word)) (original u i),optional (ntt u i)]

def stages (u : Source p) : Value α := .fields (List.ofFn (stage u))

def request (a : Value α) : HayateStageOrder.Request :=
  ⟨(elements (a.get 0)).map Value.num,(a.get 1).len,(a.get 3).tag == 1⟩

def registry (a : Value α) := (elements a).map request

theorem requested (u : Source p) (i : Slot u) :
    request (stage (α := α) u i) =
      ⟨(tables u i).map Fin.val,(queries u i).val.length,(ntt u i).isSome⟩ := by
  simp [request,stage,Value.get,elements,List.map_map,Function.comp_def,word,Value.num,vec_length]
  cases ntt u i <;> rfl

theorem registered (u : Source p) :
    registry (stages (α := α) u) = HayateStageView.raw u := by
  simp only [registry,stages,elements,List.map_ofFn,HayateStageView.raw]
  exact congrArg List.ofFn (funext (requested u))

def row (a : HayateDeferredBytes.Layout) : Value α := .fields [word a.1,vec optional a.2]

def rows (u : NativeBatch.Input p) : Value α :=
  match u.layouts with
  | some ls => .fields ((List.ofFn ls).map row)
  | none => .fields []

def layouts (u : NativeBatch.Input p) : Value α :=
  if u.explicit then .variant 1 [rows u] else .variant 0 []

end Values

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
