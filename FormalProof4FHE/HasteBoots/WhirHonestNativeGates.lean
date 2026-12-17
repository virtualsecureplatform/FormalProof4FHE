module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCanonical

@[expose] public section
/-! Allocate canonical public digit rows without spending the auxiliary multiplication slots. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGates
open NativeRootMessage (Digest)
open WhirPbsRelation (Claim)
open WhirPbsHonest (Wiring)
open WhirPbsEmit (Wire)
open WhirHonestGatePack (count pairCount)
open WhirHonestGateLayout (words total steps gates rows wiring)
open WhirPbsPlacement (gateEnd)
open WhirHonestCompleteInputs (design statement triple)
open WhirHonestCompleteBinding (Space)
open WhirHonestDecoderPublic (Plan)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
noncomputable section

variable {m n : ℕ}

def publicDigits (m n : ℕ) : Wiring m n where
  skipZero := false
  digits := fun _ _ _ => .literal 0
  pads := fun _ _ _ => ⟨0,0,by decide⟩
  finalDigits := fun _ => .literal 0

theorem empty (m n : ℕ) : count (fun _ : Fin n => (Wire.literal 0 : Wire m)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Nat.zero_add _).trans ih

theorem free (m n j k : ℕ) : words (publicDigits m n) j k = 0 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [words,ih]
    change count (fun _ : Fin n => (Wire.literal 0 : Wire m)) +
      count (fun _ : Fin n => (Wire.literal 0 : Wire m)) + 0 = 0
    rw [empty]

theorem size (m : ℕ) (x : Claim) :
    gates x (publicDigits m x.n) = 0 ∧
    rows x (publicDigits m x.n) = 4*x.n*x.d + x.n + x.d + 1 := by
  have len : steps x (publicDigits m x.n) = x.d := by
    let _ := x.nz
    unfold steps
    simp only [WhirPbsRelation.schedule,publicDigits,Bool.false_eq_true,ite_false,
      NativePBS.controls,List.length_ofFn]
  have h : total x (publicDigits m x.n) = 0 := by
    rw [total,free,zero_add]
    exact empty m x.n
  simp only [gates,rows,h,len,Nat.mul_zero,Nat.add_zero,and_self]

def extra := 2983641

theorem native (m : ℕ) (x : Claim) (ringSize : x.n = 1024) (mask : x.d = 728) :
    rows x (publicDigits m x.n) = extra := by
  rw [(size m x).2,ringSize,mask]
  rfl

variable (p : Plan) (x y : Ciphertext p.params.header.setup.config.lwe.val)

def place (d : Digest) := wiring (gateEnd (p.base.reg.template d).job) (statement p x y)
  (publicDigits p.base.m (statement p x y).n)

def reserve (c : WhirLogSelection.Case) :=
  ∀ d, let pkg := c.reg.template d
       (WhirStageAllocation.rightSlot pkg.job pkg.space).val + 1 + extra ≤ c.n

theorem space (a : Memory) (ringSize : p.params.header.setup.config.n.val = 1024)
    (mask : p.params.header.setup.config.lwe.val = 728) (room : reserve p.base) :
    Space (design p x y a (place p x y)) (triple p x y) := by
  have span (d : Digest) := WhirHonestGateLayout.compiled
    (gateEnd (p.base.reg.template d).job) (statement p x y)
    (publicDigits p.base.m (statement p x y).n) a (by
      rw [(size _ _).1,Nat.add_zero]
      exact (p.base.reg.template d).job.layout.plan.right.gates)
  constructor
  · intro d
    let pkg := p.base.reg.template d
    change WhirPbsPlacement.Fits pkg (statement p x y)
      (WhirPbsHonest.honest (statement p x y) a (place p x y d))
    unfold WhirPbsPlacement.Fits place
    rw [(span d).length,native _ _ ringSize mask]
    exact room d
  · intro d
    exact WhirHonestGateInputs.available (p.base.reg.template d).job (span d)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGates
