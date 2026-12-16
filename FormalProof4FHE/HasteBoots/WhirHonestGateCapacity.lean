module
public import FormalProof4FHE.HasteBoots.WhirHonestGateInputs

@[expose] public section
/-! Dimension bounds for arbitrary choices of literal digits, hidden digits and zero skipping. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateCapacity
open WhirPbsRelation (Claim schedule)
open WhirPbsHonest (Wiring)
open WhirPbsEmit (Wire)
open WhirHonestGatePack (count pairCount)
open WhirHonestGateLayout (steps words total gates rows)
noncomputable section

variable {m n : ℕ}

theorem digits (f : Fin n → Wire m) : count f ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [count]
    have h : WhirHonestGateSpan.hidden (f 0) ≤ 1 := by
      cases f 0 <;> simp [WhirHonestGateSpan.hidden]
    have := ih (fun i => f i.succ)
    omega

theorem rotations (w : Wiring m n) (j k : ℕ) : words w j k ≤ 2*n*k := by
  induction k generalizing j with
  | zero => simp [words]
  | succ k ih =>
    rw [words,pairCount,Nat.mul_succ]
    have := ih (j+1)
    have := digits (w.digits j false)
    have := digits (w.digits j true)
    omega

variable (x : Claim) (w : Wiring m x.n)

theorem scheduled : steps x w ≤ x.d := by
  let _ := x.nz
  let front := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  have len : (NativePBS.controls x.key front).length = x.d := by
    rw [NativePBS.controls,List.length_ofFn]
  change (schedule w.skipZero (NativePBS.controls x.key front)).length ≤ x.d
  unfold schedule
  split
  · exact (List.length_filter_le _ _).trans len.le
  · exact len.le

def hidden := 2*x.n*x.d + x.n
def gateLimit := 65 * hidden x
def rowLimit := 4*x.n*x.d + x.n + x.d + 1 + 66 * hidden x

theorem wordBound : total x w ≤ hidden x :=
  Nat.add_le_add ((rotations w 0 _).trans (Nat.mul_le_mul_left _ (scheduled x w)))
    (digits w.finalDigits)

theorem gateBound : gates x w ≤ gateLimit x :=
  Nat.mul_le_mul_left 65 (wordBound x w)

theorem rowBound : rows x w ≤ rowLimit x := by
  unfold rows rowLimit
  have := scheduled x w
  have := wordBound x w
  gcongr

end
end FormalProof4FHE.HasteBoots.WhirHonestGateCapacity
