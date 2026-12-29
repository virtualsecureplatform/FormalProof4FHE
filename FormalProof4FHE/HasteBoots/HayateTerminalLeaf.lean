module
public import FormalProof4FHE.HasteBoots.HayateProjectedSources
public import FormalProof4FHE.HasteBoots.HayateLookupColumns

@[expose] public section
/-!
# Mult-GKR leaf equations on the sent source vector

The direct slots and virtual affine slot use the same field
values as the normalized WHIR tuple. Multiplicities determine
the jobs, but have no effect on the leaf evaluation.
-/
namespace FormalProof4FHE.HasteBoots.HayateTerminalLeaf

open HayateGoldSix (K)
open HayateGkr (Data Output)
open HayateLookupRequests (Affine Spec Sources plan)
open HayateLookupColumns (row_sum)
open HayateProjectedSources (Sent)
open HayateMultiplicity (Provided)
open HayatePayload (Stream)
open HayateHistory (Page)
open WhirSharedSumcheck (folds)
open WhirAuxLinear (combine)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {I : Type} {s j n slot : ℕ} {z : Page} {lift : Bool} {xs : Stream}

def affine (a : Affine s) (v : Fin s → K) :=
  HayateLookupTables.cast a.constant + (a.terms.map fun t => HayateLookupTables.cast t.1 * v t.2).sum

def value (t : Spec s) (v : Fin s → K) (h : Fin (t.table.degree+1)) :=
  match t.linear with
  | some a => affine a v
  | none => v (t.slots h)

def Check (spec : Fin (j+1) → Spec s) (z : Page) (lift : Bool) (out : Output j n) :=
  ∃ v : Fin s → K, Sent z lift v ∧
    ∀ l, out.tree.values l = (out.coins l).2 + combine (value (spec l) v) (out.coins l).1

theorem linear (a : Affine s) (src : Sources s I) (i : I) (x : List K) :
    affine a (fun h => folds x (src h i) 0) = folds x (a.value src i) 0 := by
  let coeff := fun m : Fin a.terms.length => HayateLookupTables.cast (a.terms.get m).1
  let col := fun m : Fin a.terms.length => src (a.terms.get m).2 i
  have eq : a.value src i =
      (fun k => HayateLookupTables.cast a.constant + ∑ m, coeff m * col m k) := by
    funext k
    exact congrArg (HayateLookupTables.cast a.constant + ·)
      (row_sum a.terms (fun t => HayateLookupTables.cast t.1 * src t.2 i k)).symm
  rw [eq,HayateGkr.linear]
  exact congrArg (HayateLookupTables.cast a.constant + ·)
    (row_sum a.terms (fun t => HayateLookupTables.cast t.1 * folds x (src t.2 i) 0)).symm

theorem eval (t : Spec s) (src : Sources s I) (i : I) (x : List K)
    (h : Fin (t.table.degree+1)) :
    value t (fun l => folds x (src l i) 0) h =
      folds x ((t.request src).source i h) 0 := by
  simp only [value,Spec.request]
  cases t.linear
  · rfl
  · exact linear _ _ _ _

theorem authenticated (spec : Fin (j+1) → Spec s) (src : Sources s I)
    {fit : j+1 < 2^64} (jobs : Data I j n)
    (proof : Provided (plan spec src fit) xs slot jobs.tasks)
    (out : Output j n) (i : I)
    (sent : Sent z lift (fun h => folds (List.ofFn out.tree.point) (src h i) 0))
    (ok : Check spec z lift out) :
    ∃ a : jobs.Values, jobs.terminal a out ∧ jobs.authentic a out i := by
  obtain ⟨v,read,leaf⟩ := ok
  obtain rfl := HayateProjectedSources.unique read sent
  obtain ⟨m,_,valid,eq⟩ := proof
  cases jobs with
  | mk tasks path width height =>
    change _ = tasks at eq
    subst tasks
    exact ⟨fun l => value (spec l) _,leaf,fun l h => eval (spec l) src i _ h⟩

theorem determined {jobs : Data I j n} {out : Output j n} {i : I}
    {x y : jobs.Values} (hx : jobs.authentic x out i) (hy : jobs.authentic y out i) :
    x = y := by
  funext l h
  exact (hx l h).trans (hy l h).symm

end
end FormalProof4FHE.HasteBoots.HayateTerminalLeaf
