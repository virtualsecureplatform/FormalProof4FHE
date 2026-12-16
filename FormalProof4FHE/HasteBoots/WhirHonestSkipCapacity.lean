module
public import FormalProof4FHE.HasteBoots.WhirHonestMenuCompletion
import all FormalProof4FHE.HasteBoots.WhirHonestGateMaximum

@[expose] public section
/-! Tight PBS capacity for arbitrary digest-dependent wires with zero rotations skipped. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSkipCapacity
open NativeRootMessage (Digest)
open WhirPbsRelation (Claim)
open WhirPbsHonest (Wiring)
open WhirHonestGateLayout (steps words total gates rows)
open WhirHonestGateMaximum (full)
open WhirHonestGateCapacity (gateLimit rowLimit scheduled)
open WhirHonestGateTable (Table staticTest entry reads Checked design)
open WhirHonestGateInputs (check)
noncomputable section

variable {m n : ℕ}

def skip (w : Wiring m n) := {w with skipZero := true}

theorem unchanged (w : Wiring m n) (h : w.skipZero = true) : skip w = w := by
  simp [skip,← h]

variable (x : Claim)

def worst (m : ℕ) := skip (full m x.n)
def saved (m : ℕ) := x.d - steps x (worst x m)

private theorem count (m : ℕ) :
    total x (worst x m) = 2*x.n*steps x (worst x m) + x.n := by
  have h (k j : ℕ) : words (worst x m) j k = words (full m x.n) j k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [words,words,ih]; rfl
  rw [total,h,WhirHonestGateMaximum.rotations]
  exact congrArg (fun v => 2*x.n*steps x (worst x m) + v)
    (WhirHonestGateMaximum.digits m x.n)

theorem savings (m : ℕ) :
    gates x (worst x m) + 130*x.n*saved x m = gateLimit x ∧
    rows x (worst x m) + 136*x.n*saved x m = rowLimit x := by
  have sum : saved x m + steps x (worst x m) = x.d :=
    Nat.sub_add_cancel (scheduled x (worst x m))
  rw [gates,rows,count,gateLimit,rowLimit,WhirHonestGateCapacity.hidden]
  rw [← sum]
  constructor <;> ring

theorem maximum (w : Wiring m x.n) :
    gates x (skip w) ≤ gates x (worst x m) ∧ rows x (skip w) ≤ rows x (worst x m) := by
  have len : steps x (skip w) = steps x (worst x m) := rfl
  have le : total x (skip w) ≤ total x (worst x m) := by
    rw [count, total, len]
    exact Nat.add_le_add (WhirHonestGateCapacity.rotations _ _ _)
      (WhirHonestGateCapacity.digits _)
  unfold gates rows
  rw [len]
  constructor <;> gcongr

variable {ι : Type} [Fintype ι] (t : Table ι) (route : Digest → ι)
    (wire : Digest → Wiring t.c.m t.claim.n)

def capacity := staticTest t (fun _ => worst t.claim t.c.m)

theorem sufficient (pass : capacity t = true) (r : Digest) :
    check (design t route (skip ∘ wire)) r = true := by
  unfold capacity staticTest at pass
  have h := of_decide_eq_true pass (route r)
  rw [reads,Function.comp_apply]
  simp only [entry,decide_eq_true_eq] at h ⊢
  obtain ⟨a,b⟩ := maximum t.claim (wire r)
  exact ⟨(Nat.add_le_add_left a _).trans h.1,(Nat.add_le_add_left b _).trans h.2⟩

def checked : Checked where
  design := design t route (skip ∘ wire)
  ready := capacity t
  valid := sufficient t route wire

theorem exactCapacity (onto : Function.Surjective route) :
    capacity t = true ↔ ∀ (v : Digest → Wiring t.c.m t.claim.n) r,
      check (design t route (skip ∘ v)) r = true := by
  refine ⟨fun h v => sufficient t route v h,fun h => ?_⟩
  unfold capacity staticTest
  apply decide_eq_true
  intro j
  obtain ⟨r,rfl⟩ := onto j
  exact h (fun _ => full t.c.m t.claim.n) r

open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
open WhirHonestCompletionTable (Reliable)
open WhirHonestStableTable (test)

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)

def ready := capacity t && test t l aux (fun _ => gates t.claim (worst t.claim t.c.m))

theorem previous (pass : (WhirHonestGateTable.dynamicTest t &&
    test t l aux (fun _ => gateLimit t.claim)) = true) : ready t aux l = true := by
  rw [ready,capacity,← WhirHonestMenuCompletion.fixed]
  exact WhirHonestMenuCompletion.previous t _ aux l pass

theorem reliable (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)
    (pass : ready t aux l = true) :
    Reliable l aux v (checked t route wire) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (checked t route wire).valid room
  exact ⟨room,WhirHonestStableTable.table t l aux (fun _ => gates t.claim (worst t.claim t.c.m))
    route (skip ∘ wire) ok fields v (fun r => (maximum t.claim (wire r)).1) price⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestSkipCapacity
