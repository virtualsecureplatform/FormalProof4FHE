module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalRoute

@[expose] public section
/-! Compute the normalized scalar and the address of an actual row slot of a deferred opening. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateGoldSix (K)
open HayateAtomic (F V)
open HayateBase (up)
open WhirProofBytes (Vec)
open WhirMultiProof (Raw baseValue)
open HayateDeferredWeights renaming point → fieldPoint, pair → fieldPair
open HayateDeferredBytes (Question)
open HayateScalarMatrix (later vector element mix)
open HayateScalarQuery (After Broadcast cube)
open HayateMatrix (Table)
open FlatMatrixFold (index index_succ_val)
open MatrixFold (Cube foldFirst)
open WhirSharedSumcheck renaming fold → stepRow, folds → foldRows
open HayateDeferredLayout (item Top expands)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

namespace Physical
variable {q : Question} {j : ℕ} {xs : List K} {phys parent : Vec Raw}
open HayateReadRows (Plan)
open HayateReadOpening renaming Entry → CellInput
open HayateDeferredOrder (Stage Stages Column)
open HayateDeferredLayout (Source sub)
open HayateDeferredStages (Slot Good Valid queries ntt column stageAt stages at_stage column_read)
open HayateTableAliases (Compatible)
open HayateSourceSelection (Found)
open HayatePullback (Pull project)
open HayateScalarPull (pull at_point)
variable {W : Type} {r d m idx : ℕ} {p : HayateReadRows.Plan r} {lift : Bool} {u : HayateDeferredLayout.Source p}
    {s : HayateDeferredStages.Slot u} {ys : Fin r → W} {i : Fin p.count} {t : Stage p}
    {v : Vec Raw} {x : Fin r}

def Carries (t : Stage p) (ys : Fin r → W) (x : Fin r) (raw : V) :=
  ∃ b : Fin t.numRows, ys (t.address b) = ys x ∧
    ∀ l : Fin 8, t.value b l.val = up (raw l)

def Reads (entry : CellInput r) (ys : Fin r → W) (x : Fin r) (z : List K) (y : K) :=
  ∃ f : Pull entry.1.terms entry.1.queries entry.1.width,
    ys (entry.2.addr f.slot) = ys x ∧ f.matchesAt entry.2 z ∧ f.value entry.2 = y

theorem carries (ok : Compatible p ys) {c : HayateDeferredOrder.Column p}
    (sent : t.columns[idx]? = some c)
    (words : c.values[0]? = some v)
    (same : p.layout.commit c.table = p.layout.commit i)
    (sz : p.layout.rows c.table = p.layout.rows i) (j : Fin (p.layout.rows i)) :
    Carries t ys (p.global i j) (lanes v j.val) := by
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp sent
  let k : Fin (t.physical ⟨idx,bound⟩) := j.cast sz.symm
  refine ⟨t.slot ⟨idx,bound⟩ k,(congrArg ys (t.address_slot _ k)).trans
    (ok _ _ same sz k j rfl),?_⟩
  intro l
  have h := t.value_slot ⟨idx,bound⟩ k 0 l
  simp only [Nat.zero_mul,Nat.zero_add,words,Option.bind_some] at h
  exact h

theorem reads (a : Stages p) {raw : V} (sent : a[m]? = some t)
    (has : Carries t ys x raw) (query : t.queries[0]? = some q) (plain : t.transform = false)
    (form : Broadcast q xs) (min : 4 ≤ d) (size : d ≤ xs.length) :
    Reads (a.entry d) ys x (xs.take d) (element raw) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp sent
  obtain ⟨b,eq,val⟩ := has
  let j : Fin a.length := ⟨m,lt⟩
  refine ⟨HayateScalarPull.pull a.qmax (a.slot j b),(congrArg ys (a.address d j b).2).trans eq,
    HayateScalarPull.at_point (a := q) a j b form min size query plain,?_⟩
  have pos : 0 < a.qmax := HayateScalarPull.positive (a := q) a j query
  change (HayateScalarPull.pull a.qmax (a.slot j b)).value (a.request d) = element raw
  rw [HayateScalarPull.value (a := q) a j b d pos,element]
  exact Finset.sum_congr rfl fun l _ => congrArg (HayatePullback.project l * ·) (val l)

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
