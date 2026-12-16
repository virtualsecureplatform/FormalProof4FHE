module
public import FormalProof4FHE.HasteBoots.WhirHonestGateTable

@[expose] public section
/-! A wiring attaining both capacity bounds witnesses necessity for unrestricted wires. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateMaximum
open NativeRootMessage (Digest)
open WhirAuxBuilder (Cell MulRow)
open WhirPbsRelation (Claim schedule)
open WhirPbsHonest (Wiring)
open WhirPbsEmit (Wire)
open WhirHonestGatePack (count pairCount)
open WhirHonestGateLayout (steps words total gates rows)
open WhirHonestGateCapacity (hidden gateLimit rowLimit)
open WhirHonestGateTable (Table entry reads design dynamicTest enough)
open WhirHonestGateInputs (check)
noncomputable section

def cell : Cell := ⟨0,0,by decide⟩
def row (m : ℕ) : MulRow m := ⟨0,cell,cell,0,by decide⟩
def digit (m : ℕ) : Wire m := .hidden (fun _ => row m) (row m)

def full (m n : ℕ) : Wiring m n :=
  ⟨false,fun _ _ _ => digit m,fun _ _ _ => cell,fun _ => digit m⟩

private theorem digits (m n : ℕ) : count (fun _ : Fin n => digit m) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,ih]
    change 1 + n = n+1
    exact Nat.add_comm _ _

private theorem rotations (m n j k : ℕ) : words (full m n) j k = 2*n*k := by
  induction k generalizing j with
  | zero => simp [words]
  | succ k ih =>
    rw [words,ih,Nat.mul_succ]
    change count (fun _ : Fin n => digit m) + count (fun _ : Fin n => digit m) + _ = _
    rw [digits]
    omega

private theorem length (x : Claim) (m : ℕ) : steps x (full m x.n) = x.d := by
  let _ := x.nz
  let front := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  change (NativePBS.controls x.key front).length = x.d
  rw [NativePBS.controls,List.length_ofFn]

theorem attained (x : Claim) (m : ℕ) :
    gates x (full m x.n) = gateLimit x ∧ rows x (full m x.n) = rowLimit x := by
  have h : total x (full m x.n) = hidden x := by
    rw [total,rotations,length]
    exact congrArg (fun v => 2*x.n*x.d + v) (digits m x.n)
  rw [gates,rows,h,length]
  exact ⟨rfl,rfl⟩

theorem exactDynamic {ι : Type} [Fintype ι] (t : Table ι) (route : Digest → ι)
    (onto : Function.Surjective route) :
    dynamicTest t = true ↔
      ∀ (v : Digest → Wiring t.c.m t.claim.n) r, check (design t route v) r = true := by
  refine ⟨fun ok v => enough t route v ok,fun ok => ?_⟩
  unfold dynamicTest
  apply decide_eq_true
  intro j
  obtain ⟨r,rfl⟩ := onto j
  have h := ok (fun _ => full t.c.m t.claim.n) r
  rw [reads,(attained t.claim t.c.m).1,(attained t.claim t.c.m).2] at h
  exact h

end
end FormalProof4FHE.HasteBoots.WhirHonestGateMaximum
