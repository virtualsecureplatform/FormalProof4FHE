module
public import FormalProof4FHE.HasteBoots.WhirHonestWireMenu
public import FormalProof4FHE.HasteBoots.WhirHonestStableTable

@[expose] public section
/-! Reserve only the gates reached by the permitted wiring patterns for each seed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMenuCompletion
open NativeRootMessage (Digest)
open WhirPbsHonest (Wiring)
open WhirHonestGateTable (Table dynamicTest staticTest)
open WhirHonestGateCapacity (gateLimit)
open WhirHonestGateLayout (gates)
open WhirHonestWireShape (Data)
open WhirHonestWireMenu (capacity reserved limit wires checked bound)
open WhirHonestStableTable (test rows)
open WhirHonestCompletionTable (Reliable)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
noncomputable section

variable {ι : Type} [Fintype ι] (t : Table ι) {κ : ι → Type} [∀ j, Fintype (κ j)]
    (menu : ∀ j, κ j → Wiring t.c.m t.claim.n)

theorem smaller (f h : ι → ℕ) (le : ∀ j, f j ≤ h j) (pass : rows t h = true) :
    rows t f = true := by
  unfold rows WhirHonestStableRows.check at *
  apply decide_eq_true
  intro j
  apply decide_eq_true
  intro i
  obtain ⟨guard,zero⟩ := of_decide_eq_true (of_decide_eq_true pass j) i
  exact ⟨fun e he => ⟨(Nat.add_le_add_left (le j) _).trans (guard e he).1,(guard e he).2⟩,zero⟩

theorem exactRows [∀ j, Nonempty (κ j)] :
    rows t (reserved t menu) = true ↔ ∀ j k,
      let job := (t.seed j).base.job
      WhirHonestStableRows.check t.aux job.layout.plan.template
        (WhirPbsPlacement.gateEnd job + gates t.claim (menu j k)) [] = true := by
  unfold rows WhirHonestStableRows.check
  constructor
  · intro pass j k
    apply decide_eq_true
    intro i
    obtain ⟨guard,zero⟩ := of_decide_eq_true (of_decide_eq_true pass j) i
    have le : gates t.claim (menu j k) ≤ reserved t menu j :=
      Finset.le_sup (f := fun a => gates t.claim (menu j a)) (Finset.mem_univ k)
    exact ⟨fun e he => ⟨(Nat.add_le_add_left le _).trans (guard e he).1,(guard e he).2⟩,zero⟩
  · intro pass
    apply decide_eq_true
    intro j
    obtain ⟨k,_,eq⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
      (Finset.univ_nonempty : (Finset.univ : Finset (κ j)).Nonempty)
      (fun a => gates t.claim (menu j a))
    unfold reserved
    rw [eq]
    exact pass j k

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)

def ready := capacity t menu && test t l aux (reserved t menu)

theorem previous
    (pass : (dynamicTest t && test t l aux (fun _ => gateLimit t.claim)) = true) :
    ready t menu aux l = true := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  refine Bool.and_eq_true_iff.mpr ⟨WhirHonestWireMenu.unrestricted t menu room,?_⟩
  simp only [test,decide_eq_true_eq] at price ⊢
  obtain ⟨a,b,c,d⟩ := price
  exact ⟨a,b,smaller t _ _ (limit t menu) c,d⟩

theorem fixed (w : ι → Wiring t.c.m t.claim.n) :
    ready t (κ := fun _ => Unit) (fun j _ => w j) aux l =
      (staticTest t w && test t l aux (fun j => gates t.claim (w j))) := by
  rw [ready,WhirHonestWireMenu.single]
  have h : reserved t (κ := fun _ => Unit) (fun j _ => w j) = fun j => gates t.claim (w j) := by
    funext j
    simp [reserved]
  rw [h]

theorem reliable (route : Digest → ι) (pick : ∀ r, κ (route r))
    (payload : Digest → Data t.c.m t.claim.n)
    (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K) (pass : ready t menu aux l = true) :
    Reliable l aux v (checked t menu route pick payload) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (checked t menu route pick payload).valid room
  exact ⟨room,WhirHonestStableTable.table t l aux (reserved t menu) route
    (wires t menu route pick payload) ok fields v (bound t menu route pick payload) price⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestMenuCompletion
