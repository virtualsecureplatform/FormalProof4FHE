module
public import FormalProof4FHE.HasteBoots.WhirHonestWireShape

@[expose] public section
/-! Check each permitted wiring pattern once, independently of the digest and row data. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireMenu
open NativeRootMessage (Digest)
open WhirPbsHonest (Wiring)
open WhirHonestGateTable (Table entry design Checked reads dynamicTest staticTest)
open WhirHonestGateCapacity (gateLimit gateBound rowLimit rowBound)
open WhirHonestGateLayout (gates rows)
open WhirHonestGateInputs (check)
open WhirHonestWireShape (Data data size original)
noncomputable section

variable {ι : Type} [Fintype ι] (t : Table ι) {κ : ι → Type} [∀ j, Fintype (κ j)]
    (menu : ∀ j, κ j → Wiring t.c.m t.claim.n)

def capacity := decide (∀ j k, entry t j (gates t.claim (menu j k)) (rows t.claim (menu j k)) = true)

def reserved (j : ι) := Finset.univ.sup fun k => gates t.claim (menu j k)

omit [Fintype ι] in
theorem limit (j : ι) : reserved t menu j ≤ gateLimit t.claim :=
  Finset.sup_le fun k _ => gateBound t.claim (menu j k)

theorem unrestricted (pass : dynamicTest t = true) : capacity t menu = true := by
  unfold dynamicTest at pass
  unfold capacity
  apply decide_eq_true
  intro j k
  have room := of_decide_eq_true pass j
  simp only [entry,decide_eq_true_eq] at room ⊢
  exact ⟨(Nat.add_le_add_left (gateBound t.claim (menu j k)) _).trans room.1,
    (Nat.add_le_add_left (rowBound t.claim (menu j k)) _).trans room.2⟩

theorem single (w : ι → Wiring t.c.m t.claim.n) :
    capacity t (κ := fun _ => Unit) (fun j _ => w j) = staticTest t w := by
  apply Bool.eq_iff_iff.mpr
  simp [capacity,staticTest]

variable (route : Digest → ι) (pick : ∀ r, κ (route r))
    (payload : Digest → Data t.c.m t.claim.n)

def wires (r : Digest) := WhirHonestWireShape.bind (menu (route r) (pick r)) (payload r)

omit [Fintype ι] in
theorem bound (r : Digest) :
    gates t.claim (wires t menu route pick payload r) ≤ reserved t menu (route r) := by
  unfold wires
  rw [(size ..).1]
  exact Finset.le_sup (f := fun k => gates t.claim (menu (route r) k)) (Finset.mem_univ (pick r))

theorem sufficient (pass : capacity t menu = true) (r : Digest) :
    check (design t route (wires t menu route pick payload)) r = true := by
  rw [reads]
  unfold wires
  rw [(size ..).1,(size ..).2]
  unfold capacity at pass
  exact of_decide_eq_true pass (route r) (pick r)

def checked : Checked where
  design := design t route (wires t menu route pick payload)
  ready := capacity t menu
  valid := sufficient t menu route pick payload

theorem exactCapacity (onto : Function.Surjective route) :
    capacity t menu = true ↔ ∀ r (k : κ (route r)) (d : Data t.c.m t.claim.n),
      check (design t route (fun _ => WhirHonestWireShape.bind (menu (route r) k) d)) r = true := by
  constructor
  · intro pass r k d
    rw [reads,(size ..).1,(size ..).2]
    unfold capacity at pass
    exact of_decide_eq_true pass (route r) k
  · intro pass
    unfold capacity
    apply decide_eq_true
    intro j k
    obtain ⟨r,rfl⟩ := onto j
    have h := pass r k (data (menu (route r) k))
    rw [reads,original] at h
    exact h

end
end FormalProof4FHE.HasteBoots.WhirHonestWireMenu
