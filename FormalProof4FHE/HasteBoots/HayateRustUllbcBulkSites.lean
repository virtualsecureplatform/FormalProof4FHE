module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkGuards

@[expose] public section
/-!
# Locate the nested call, SHAKE events and both return markers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkSites

open HayateRustSource
open HayateRustMir (Instruction SiteRef Poll)
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcBulkFrame (method)
open HayateRustUllbcBulkStage (route)
open HayateRustUllbcTableState (noTrailer)
open HayateRustUllbcFixedCalls (raw)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {bb : BasicBlock} {op : Instruction} {j k d : Nat}
    {ref job : SiteRef} {how : Poll} {ph : Phase}
def childSite : SiteRef := ⟨1,0,12⟩
def newSite : SiteRef := ⟨3,0,98⟩
def updateSite : SiteRef := ⟨4,0,108⟩
def resetSite : SiteRef := ⟨5,0,114⟩
def singleSite : SiteRef := ⟨6,0,20⟩
def returnSite : SiteRef := ⟨6,0,120⟩

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def test (j k : Nat) : Instruction → Bool
  | .put .. => true
  | .visit ref => decide (j = 6 ∧ k = 2 ∧ ref = childSite) ||
      decide (j = 49 ∧ k = 1 ∧ ref = newSite) ||
      decide (j = 54 ∧ k = 1 ∧ ref = updateSite) ||
      decide (j = 57 ∧ k = 2 ∧ ref = resetSite) ||
      decide (j = 10 ∧ k = 0 ∧ ref = singleSite) ||
      decide (j = 60 ∧ k = 0 ∧ ref = returnSite)
  | .unwrap d => decide (j = 26 ∧ k = 4 ∧ d = 25)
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
    (bb.number = 6 ∧ k = 2 ∧ ref = childSite) ∨
      (bb.number = 49 ∧ k = 1 ∧ ref = newSite) ∨
      (bb.number = 54 ∧ k = 1 ∧ ref = updateSite) ∨
      (bb.number = 57 ∧ k = 2 ∧ ref = resetSite) ∨
      (bb.number = 10 ∧ k = 0 ∧ ref = singleSite) ∨
      (bb.number = 60 ∧ k = 0 ∧ ref = returnSite) := by
  have h := step hit live pos
  simpa only [test,Bool.or_eq_true,decide_eq_true_eq,or_assoc] using h

theorem marker10 (hit : source method bb.number = some bb) (here : bb.number = 10)
    (phase : (phases method bb)[0]? = some ph) : ph.action = .emit := by
  rw [here] at hit
  have eq : source method 10 = some (raw method 10) := rfl
  cases eq.symm.trans hit
  let end₀ := (phases method (raw method 10))[0]'(by decide +kernel)
  have e : (phases method (raw method 10))[0]? = some end₀ := rfl
  rw [← Option.some.inj (e.symm.trans phase)]
  rfl

theorem marker60 (hit : source method bb.number = some bb) (here : bb.number = 60)
    (phase : (phases method bb)[0]? = some ph) : ph.action = .emit := by
  rw [here] at hit
  have eq : source method 60 = some (raw method 60) := rfl
  cases eq.symm.trans hit
  let end₀ := (phases method (raw method 60))[0]'(by decide +kernel)
  have e : (phases method (raw method 60))[0]? = some end₀ := rfl
  rw [← Option.some.inj (e.symm.trans phase)]
  rfl

theorem no_trailer (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (here : siteHooks method bb.number = .trailer ref) : False := by
  have off := (ok hit live).1
  rw [here] at off
  contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkSites
