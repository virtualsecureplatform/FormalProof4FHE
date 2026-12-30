module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableVerified

@[expose] public section
/-!
# Certify both child sites and the normal return in verify_table_group
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSites

open HayateRustSource
open HayateRustMir (Instruction SiteRef Poll)
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcGroupLayout (worker)
open HayateRustUllbcGroupRoute (route)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {bb : BasicBlock} {op : Instruction} {j k d : Nat}
    {ref job : SiteRef} {how : Poll} {ph : Phase}
def hashSite : SiteRef := ⟨1,0,8⟩
def pathSite : SiteRef := ⟨2,0,38⟩
def returnSite : SiteRef := ⟨3,0,48⟩

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

/-- Check the exact call occurrences along the successful route,
    including their destinations and the polarity of the Merkle vote. -/
def test (j k : Nat) : Instruction → Bool
  | .put .. => true
  | .invoke ref d .result none =>
    decide (j = 4 ∧ k = 1 ∧ ref = hashSite ∧ d = 15)
  | .invoke ref d .expectTrue none =>
    decide (j = 19 ∧ k = 3 ∧ ref = pathSite ∧ d = 29)
  | .visit ref => decide (j = 24 ∧ k = 0 ∧ ref = returnSite)
  | _ => false

def valid (bb : BasicBlock) :=
  if bb.number ∈ route then
    noTrailer (siteHooks worker bb.number) &&
      (List.range (instructions worker bb).length).all fun k =>
        ((instructions worker bb)[k]?).all (test bb.number k)
  else true

theorem verified : (sourceBody worker).blocks.all valid = true := by decide +kernel

theorem ok (hit : source worker bb.number = some bb) (live : bb.number ∈ route) :
    noTrailer (siteHooks worker bb.number) = true ∧
    (List.range (instructions worker bb).length).all (fun k =>
      ((instructions worker bb)[k]?).all (test bb.number k)) = true := by
  have h := List.all_eq_true.mp verified bb (source_mem hit)
  rwa [valid,ite_eq_left live,Bool.and_eq_true] at h

theorem step (hit : source worker bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions worker bb)[k]? = some op) : test bb.number k op = true := by
  have h := List.all_eq_true.mp (ok hit live).2 k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos] at h
  exact h
theorem poll (hit : source worker bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions worker bb)[k]? = some (.invoke ref d how none)) :
    (bb.number = 4 ∧ k = 1 ∧ ref = hashSite ∧ d = 15 ∧ how = .result) ∨
    (bb.number = 19 ∧ k = 3 ∧ ref = pathSite ∧ d = 29 ∧ how = .expectTrue) := by
  have h := step hit live pos
  cases how <;> simp only [test,decide_eq_true_eq] at h <;> try contradiction
  all_goals obtain ⟨j,rfl,rfl,rfl⟩ := h
  all_goals first | exact .inl ⟨j,rfl,rfl,rfl,rfl⟩ | exact .inr ⟨j,rfl,rfl,rfl,rfl⟩

theorem marker (hit : source worker bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions worker bb)[k]? = some (.visit ref))
    (phase : (phases worker bb)[k]? = some ph) :
    bb.number = 24 ∧ k = 0 ∧ ref = returnSite ∧ ph.action = .emit := by
  have h := step hit live pos
  rw [test,decide_eq_true_eq] at h
  obtain ⟨j,rfl,rfl⟩ := h
  rw [j] at hit
  have eq : source worker 24 = some HayateRustUllbcGroupSelect.done := rfl
  cases eq.symm.trans hit
  let end₀ := (phases worker HayateRustUllbcGroupSelect.done)[0]'(by decide +kernel)
  have e : (phases worker HayateRustUllbcGroupSelect.done)[0]? = some end₀ := rfl
  rw [← Option.some.inj (e.symm.trans phase)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem no_trailer (hit : source worker bb.number = some bb) (live : bb.number ∈ route)
    (here : siteHooks worker bb.number = .trailer ref) : False := by
  have off := (ok hit live).1
  rw [here] at off
  contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSites
