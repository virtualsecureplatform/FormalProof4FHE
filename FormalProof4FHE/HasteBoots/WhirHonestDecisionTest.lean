module
public import FormalProof4FHE.HasteBoots.WhirHonestReachableScore

@[expose] public section
/-! Characterize the finite test by the actual per-digest design, independently of its indexing. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDecisionTest
open NativeRootMessage (Digest)
open WhirHonestReachable (Keys capacity checked rows wires image)
open WhirHonestReachableScore (ready score count exactScore)
open WhirHonestGateTable (Table design)
open WhirHonestGateInputs (Design build check)
open WhirHonestQueryInputs (fixed plans)
open WhirPbsHonest (Wiring)
open WhirHonestWireShape (Data)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)

def criterion (i : Design) :=
  ∃ ok : ∀ r, check i r = true,
    0 < i.c.attempts ∧ WhirHonestCheckedRoutes.test i.c = true ∧
    (∀ r, WhirHonestStableRows.test (fixed (build i ok)) (plans (build i ok) r) r = true) ∧
    (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1 ∧
    ∀ r, score (WhirHonestGateTable.all i) aux l (count (WhirHonestGateTable.all i) r) = true

variable {ι α : Type} [Fintype α] (t : Table ι) (keys : Keys α) (route : α → ι)
    (pattern : α → Wiring t.c.m t.claim.n) (payload : Digest → Data t.c.m t.claim.n)

theorem exactTest : ready t route pattern aux l = true ↔
    criterion aux l (checked t keys route pattern payload).design := by
  rw [ready,Bool.and_eq_true,decide_eq_true_eq,exactScore t keys route aux l]
  have room := WhirHonestReachable.exactCapacity t keys route pattern payload
  constructor
  · rintro ⟨capacityOk,a,b,c,d,e,f,h⟩
    have ok := room.mp capacityOk
    exact ⟨ok,a,b,(WhirHonestReachable.exactRows t keys route pattern payload ok).mp c,d,e,f,h⟩
  · rintro ⟨ok,a,b,c,d,e,f,h⟩
    exact ⟨room.mpr ok,a,b,(WhirHonestReachable.exactRows t keys route pattern payload ok).mpr c,
      d,e,f,h⟩

theorem invariant {β ρ : Type} [Fintype β] (u : Table ρ) (other : Keys β)
    (select : β → ρ) (shape : β → Wiring u.c.m u.claim.n) (data : Digest → Data u.c.m u.claim.n)
    (same : (checked t keys route pattern payload).design =
      (checked u other select shape data).design) :
    ready t route pattern aux l = ready u select shape aux l := by
  apply Bool.eq_iff_iff.mpr
  rw [exactTest aux l t keys route pattern payload,same,exactTest aux l u other select shape data]

section
variable {β : Type} (choose : Digest → β) (entry : β → ι) (shape : β → Wiring t.c.m t.claim.n)

local instance rangeFinite : Fintype (Set.range choose) := (Set.finite_range choose).fintype

def reference := ready t (fun j : Set.range choose => entry j.val)
  (fun j => shape j.val) aux l

theorem exactReference : reference aux l t choose entry shape = true ↔
    criterion aux l (design t (entry ∘ choose)
      (fun r => WhirHonestWireShape.bind (shape (choose r)) (payload r))) :=
  exactTest aux l t (image choose) (fun j => entry j.val) (fun j => shape j.val) payload

end

open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirGoldFour (K)
open WhirHonestQueryBounds (failure)
open InputIndexedOracle (law)

private theorem peak {δ : Type} [Fintype δ] [Nonempty δ] (f : δ → ℕ) :
    ∃ r, ∀ a, f a ≤ f r := by
  obtain ⟨r,_,eq⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
    (Finset.univ_nonempty : (Finset.univ : Finset δ).Nonempty) f
  exact ⟨r,fun a => (Finset.le_sup (f := f) (Finset.mem_univ a)).trans eq.le⟩

theorem completion (i : Design) (fields : Roots → Fields i.c.index i.c.k) (v : ℕ → K)
    (pass : criterion aux l i) :
    ∃ ok : ∀ r, check i r = true,
      law (failure (build i ok) aux l fields v) ≤ 1 / 2^128 := by
  obtain ⟨ok,tries,routes,seed,grind,w0,w3,cost⟩ := pass
  let c := count (WhirHonestGateTable.all i)
  obtain ⟨r,upper⟩ := peak c
  refine ⟨ok,WhirHonestStableEstimate.calibrated (build i ok) aux l fields v tries routes
    seed grind w0 w3 (c r) ?_ ?_⟩
  · intro a
    exact upper a
  · rw [WhirHonestCompletionLimit.formula]
    exact cost r

/-- A byte projection and the exact image of its routing function give the same test. -/
theorem projected {β : Type} (s : Finset (Fin 64)) (choose : (s → InputIndexedOracle.Byte) → β)
    (entry : β → ι) (shape : β → Wiring t.c.m t.claim.n) :
    ready t (entry ∘ choose) (shape ∘ choose) aux l =
      reference aux l t (choose ∘ (WhirHonestReachable.bytes s).read) entry shape := by
  let data := fun r => WhirHonestWireShape.data (shape (choose ((WhirHonestReachable.bytes s).read r)))
  apply Bool.eq_iff_iff.mpr
  rw [exactTest aux l t (WhirHonestReachable.bytes s) _ _ data,
    exactReference aux l t data (choose ∘ (WhirHonestReachable.bytes s).read) entry shape]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestDecisionTest
