module
public import FormalProof4FHE.HasteBoots.WhirHonestGateCapacity

@[expose] public section
/-! Check registry capacity once per table entry, before any oracle read. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateTable
open NativeRootMessage (Digest)
open WhirHonestGateInputs (Design check build)
open WhirHonestGateLayout (gates rows)
open WhirHonestGateCapacity (gateLimit rowLimit gateBound rowBound)
open WhirHonestQueryInputs (Inputs Seed)
open WhirHonestEncodedReader (Bank)
open WhirPbsRelation (Claim)
open WhirPbsHonest (Wiring)
open WhirPbsPlacement (gateEnd)
open WhirStageAllocation (rightSlot)
open WhirLogSelection (Case)
open WhirOtp (Memory)
noncomputable section

structure Table (ι : Type) where
  c : Case
  claim : Claim
  aux : Memory
  br : Bank c.rl
  ks : Bank c.rr
  seed : ι → Seed c br ks

structure Checked where
  design : Design
  ready : Bool
  valid : ready = true → ∀ r, check design r = true

def inputs (s : Checked) (h : s.ready = true) : Inputs := build s.design (s.valid h)

variable {ι : Type} (t : Table ι) (route : Digest → ι)
    (w : ι → Wiring t.c.m t.claim.n) (v : Digest → Wiring t.c.m t.claim.n)

def design : Design := ⟨t.c,t.claim,t.aux,v,t.br,t.ks,fun r => t.seed (route r)⟩

def entry (j : ι) (g n : ℕ) : Bool :=
  let pkg := (t.seed j).base
  decide (gateEnd pkg.job + g ≤ t.c.m + 1 ∧
    (rightSlot pkg.job pkg.space).val + 1 + n ≤ t.c.n)

theorem reads (r : Digest) :
    check (design t route v) r =
      entry t (route r) (gates t.claim (v r)) (rows t.claim (v r)) := rfl

variable [Fintype ι]

def staticTest : Bool :=
  decide (∀ j, entry t j (gates t.claim (w j)) (rows t.claim (w j)) = true)

def fixedWires : Checked where
  design := design t route (w ∘ route)
  ready := staticTest t w
  valid h r := by
    unfold staticTest at h
    exact (of_decide_eq_true h) (route r)

theorem exactTest (onto : Function.Surjective route) :
    (fixedWires t route w).ready = true ↔
      ∀ r, check (design t route (w ∘ route)) r = true := by
  refine ⟨(fixedWires t route w).valid,fun ok => ?_⟩
  unfold fixedWires staticTest
  apply decide_eq_true
  intro j
  obtain ⟨r,rfl⟩ := onto j
  exact ok r

def dynamicTest : Bool :=
  decide (∀ j, entry t j (gateLimit t.claim) (rowLimit t.claim) = true)

theorem enough (ok : dynamicTest t = true) (r : Digest) :
    check (design t route v) r = true := by
  rw [reads]
  have h : ∀ j, entry t j (gateLimit t.claim) (rowLimit t.claim) = true :=
    by unfold dynamicTest at ok; exact of_decide_eq_true ok
  have room := h (route r)
  simp only [entry,decide_eq_true_eq] at room ⊢
  exact ⟨(Nat.add_le_add_left (gateBound t.claim (v r)) _).trans room.1,
    (Nat.add_le_add_left (rowBound t.claim (v r)) _).trans room.2⟩

def dynamicWires : Checked where
  design := design t route v
  ready := dynamicTest t
  valid := enough t route v

def all (i : Design) : Table Digest := ⟨i.c,i.claim,i.aux,i.br,i.ks,i.seeds⟩

/-- Extensional reference case. A literal full digest table is too large to enumerate. -/
def reference (i : Design) := fixedWires (all i) id i.wires

theorem referenceTest (i : Design) :
    (reference i).ready = true ↔ ∀ r, check i r = true :=
  exactTest (all i) id i.wires Function.surjective_id

theorem unchanged (i : Design) (h : ∀ r, check i r = true) :
    inputs (reference i) ((referenceTest i).mpr h) = build i h := rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestGateTable
