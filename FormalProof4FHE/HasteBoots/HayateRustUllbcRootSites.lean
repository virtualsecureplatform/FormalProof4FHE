module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootGuards

@[expose] public section
/-!
# Locate both commitment binders and the return marker on successful paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootSites

open HayateRustSource
open HayateRustMir (Instruction SiteRef Poll)
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcRootFrame (method)
open HayateRustUllbcRootFlow (route)
open HayateRustUllbcTableState (noTrailer)
open HayateRustUllbcFixedCalls (raw)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {bb : BasicBlock} {op : Instruction} {j k d : Nat}
    {ref job : SiteRef} {how : Poll} {ph : Phase}
def liftSite : SiteRef := ⟨1,0,34⟩
def plainSite : SiteRef := ⟨2,0,36⟩
def returnSite : SiteRef := ⟨3,0,22⟩

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def test (j k : Nat) : Instruction → Bool
  | .put .. => true
  | .visit ref => decide (j = 17 ∧ k = 1 ∧ ref = liftSite ∨
      j = 18 ∧ k = 1 ∧ ref = plainSite ∨
      j = 11 ∧ k = 3 ∧ ref = returnSite)
  | _ => false

def valid (bb : BasicBlock) :=
  if bb.number ∈ route then
    noTrailer (siteHooks method bb.number) &&
      (List.range (instructions method bb).length).all fun k =>
        ((instructions method bb)[k]?).all (test bb.number k)
  else true

theorem verified : (sourceBody method).blocks.all valid = true := by decide +kernel

theorem ok (hit : source method bb.number = some bb) (live : bb.number ∈ route) :
    noTrailer (siteHooks method bb.number) = true ∧
    (List.range (instructions method bb).length).all (fun k =>
      ((instructions method bb)[k]?).all (test bb.number k)) = true := by
  have h := List.all_eq_true.mp verified bb (source_mem hit)
  rwa [valid,ite_eq_left live,Bool.and_eq_true] at h

theorem step (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions method bb)[k]? = some op) : test bb.number k op = true := by
  have h := List.all_eq_true.mp (ok hit live).2 k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos] at h
  exact h
theorem visits (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions method bb)[k]? = some (.visit ref)) :
    (bb.number = 17 ∧ k = 1 ∧ ref = liftSite) ∨
    (bb.number = 18 ∧ k = 1 ∧ ref = plainSite) ∨
    (bb.number = 11 ∧ k = 3 ∧ ref = returnSite) := by
  have h := step hit live pos
  rwa [test,decide_eq_true_eq] at h

theorem marker (hit : source method bb.number = some bb) (here : bb.number = 11)
    (phase : (phases method bb)[3]? = some ph) : ph.action = .emit := by
  rw [here] at hit
  have eq : source method 11 = some (raw method 11) := rfl
  cases eq.symm.trans hit
  let end₀ := (phases method (raw method 11))[3]'(by decide +kernel)
  have e : (phases method (raw method 11))[3]? = some end₀ := rfl
  rw [← Option.some.inj (e.symm.trans phase)]
  rfl

theorem no_trailer (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (here : siteHooks method bb.number = .trailer ref) : False := by
  have off := (ok hit live).1
  rw [here] at off
  contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootSites
