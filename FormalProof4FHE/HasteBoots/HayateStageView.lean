module
public import FormalProof4FHE.HasteBoots.HayateOpeningCosts
public import FormalProof4FHE.HasteBoots.HayateStageQueries
public import FormalProof4FHE.HasteBoots.HayateDeferredParser

@[expose] public section
/-!
# From deferred bytes to ordered requests

Project the stage, table and query lists before any permutations.
The same projection determines all dimensions used by the batch
polynomial. The transform bit comes from the optional NTT frame.
-/
namespace FormalProof4FHE.HasteBoots.HayateStageView

open HayateReadRows (Plan)
open HayateDeferredOrder (Stage Column Stages)
open HayateDeferredLayout (Source readSource)
open HayateDeferredStages (Valid stages Slot tables queries ntt stageAt)
open HayateStageOrder (Request Same)
open HayateStageCost (cost charge bill)
open HayateStageQueries (peak)
open HayateHistory (Page)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {r : ℕ} {p : Plan r} {lift : Bool}

def equal (p : Plan r) : Same := fun i j =>
  if hi : i < p.count then
    if hj : j < p.count then decide (p.layout.commit ⟨i,hi⟩ = p.layout.commit ⟨j,hj⟩)
    else false
  else false

theorem equal_iff (i j : Fin p.count) :
    equal p i.val j.val = true ↔ p.layout.commit i = p.layout.commit j := by
  simp [equal,i.isLt,j.isLt]

def project (s : Stage p) : Request :=
  ⟨s.columns.map fun c => c.table.val, s.queries.length, s.transform⟩

def view (l : Stages p) := l.map project

def raw (u : Source p) : List Request := List.ofFn fun s : Slot u =>
  ⟨(tables u s).map (·.val), (queries u s).val.length, (ntt u s).isSome⟩

theorem projected (u : Source p) (ok : Valid u lift) :
    view (stages u ok) = raw u := by
  simp only [view,stages,raw,List.map_ofFn]
  apply congrArg List.ofFn
  funext s
  simp only [Function.comp_apply,stageAt,project,List.map_ofFn,Request.mk.injEq,
    and_true]
  apply List.ext_getElem
  · simp
  intro i _ _
  simp [HayateDeferredStages.column,HayateDeferredStages.index]

theorem integer_sum {A : Type} (l : List A) (f : A → ℕ) :
    ∑ i : Fin l.length, f (l.get i) = cost f l := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    change ∑ i : Fin (l.length+1), f ((a :: l).get i) = _
    rw [Fin.sum_univ_succ,HayateStageCost.cons]
    exact congrArg (f a + ·) ih

theorem rows (s : Stage p) (h : ℕ → ℕ) (shape : ∀ i, p.layout.rows i = h i.val) :
    s.numRows = charge h (project s) := by
  simp only [Stage.numRows,Stage.physical,shape,charge,project,cost,List.map_map]
  exact integer_sum s.columns (fun c => h c.table.val)

theorem total (l : Stages p) (h : ℕ → ℕ) (shape : ∀ i, p.layout.rows i = h i.val) :
    l.total = bill h (view l) := by
  simp only [Stages.total,Stages.heights,rows _ h shape,bill,view,cost,List.map_map]
  exact integer_sum l (fun s => charge h (project s))

theorem maximum (l : Stages p) : l.qmax = peak (view l) := by
  simp only [Stages.qmax,view,peak,List.map_map]
  rfl

variable {ctx : Digest} {z : Page} {expected : List Request}

def Ordered (p : Plan r) (ctx : Digest) (lift : Bool) (z : Page) (expected : List Request) :=
  ∀ u, readSource p ctx lift z = some u → raw u = expected

theorem observed (order : Ordered p ctx lift z expected) {u : Source p}
    (sent : readSource p ctx lift z = some u) (ok : Valid u lift) :
    view (stages u ok) = expected :=
  (projected _ ok).trans (order u sent)

theorem item (order : Ordered p ctx lift z expected) {u : Source p}
    (sent : readSource p ctx lift z = some u) (s : Slot u) :
    expected[s.val]? = some ⟨(tables u s).map (·.val),
      (queries u s).val.length, (ntt u s).isSome⟩ := by
  rw [← order u sent]
  simp [raw,s.isLt]

end
end FormalProof4FHE.HasteBoots.HayateStageView
