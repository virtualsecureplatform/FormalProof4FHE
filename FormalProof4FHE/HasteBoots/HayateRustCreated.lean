module
public import FormalProof4FHE.HasteBoots.HayateRustOrigin

@[expose] public section
/-!
# Kernel check of the release transcript creation order
-/
namespace FormalProof4FHE.HasteBoots.HayateRustCreated

open HayateRustFlow HayateRustCalls HayateRustRun HayateRustAtFrame
open HayateRustSource HayateRustBootstrap
open HayateRustOrigin
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {es : List (Line α S)} {model : Model α} {a : Call α}
    {i : Nat} {x y : S} {invoke : HayateRustOperands.Invoke α S}
def checked (i : Nat) := sound (library i) (method i) (plan i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 54000 in
private theorem finite : (List.range 183).all checked = true := by decide +kernel

theorem known (i : Nat) : checked i = true := by
  by_cases h : i < 183
  · exact List.all_eq_true.mp finite i (List.mem_range.mpr h)
  obtain ⟨n,rfl⟩ : ∃ n, i = n + 183 := ⟨i - 183,by omega⟩
  have same : library (n + 183) = library 0 := rfl
  have set : method (n + 183) = method 0 := by
    unfold method entryPoint general.id callReadyDirect.id
    have h : 175 ≤ n + 183 := by omega
    simp [h]
  have active : plan (n + 183) = plan 0 := by
    unfold plan
    have aux : n + 183 ≠ trustedParent.id := by unfold trustedParent.id; omega
    rw [ite_eq_right aux,same,ite_eq_right (by decide +kernel)]
  rw [checked,same,set,active]
  exact List.all_eq_true.mp finite 0 (by simp)

theorem checked_path {u v : Bool} (h : Facts model invoke i a x y es)
    (profile : Current i a) (entry : (method i).step u = some v) :
    Session (library i) u es v := by
  have test := List.all_eq_true.mp (known i) u (by cases u <;> simp)
  rw [entry] at test
  exact session (order h profile) test
end
end FormalProof4FHE.HasteBoots.HayateRustCreated
