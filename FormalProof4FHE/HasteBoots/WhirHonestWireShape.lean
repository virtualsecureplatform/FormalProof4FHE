module
public import FormalProof4FHE.HasteBoots.WhirHonestGateMaximum

@[expose] public section
/-! Separate wiring choices that affect PBS capacity from digest-dependent row data. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireShape
open WhirAuxBuilder (Cell MulRow)
open WhirPbsRelation (Claim)
open WhirPbsHonest (Wiring)
open WhirPbsEmit (Wire)
open WhirHonestGateSpan (hidden)
open WhirHonestGatePack (count pairCount)
open WhirHonestGateLayout (steps words total gates rows)
open WhirHonestGateMaximum (row)
noncomputable section

variable {m n : ℕ}

structure Digit (m : ℕ) where
  literal : NativeFields.Goldilocks
  bits : Fin 64 → MulRow m
  guard : MulRow m

structure Data (m n : ℕ) where
  digits : ℕ → Bool → Fin n → Digit m
  pads : ℕ → Bool → Fin n → Cell
  finalDigits : Fin n → Digit m

def read : Wire m → Digit m
  | .literal x => ⟨x,fun _ => row m,row m⟩
  | .hidden bits guard => ⟨0,bits,guard⟩

def data (w : Wiring m n) : Data m n :=
  ⟨fun j b i => read (w.digits j b i),w.pads,fun i => read (w.finalDigits i)⟩

def digit (shape : Wire m) (d : Digit m) : Wire m :=
  match shape with
  | .literal _ => .literal d.literal
  | .hidden _ _ => .hidden d.bits d.guard

def bind (w : Wiring m n) (d : Data m n) : Wiring m n :=
  ⟨w.skipZero,fun j b i => digit (w.digits j b i) (d.digits j b i),d.pads,
    fun i => digit (w.finalDigits i) (d.finalDigits i)⟩

private theorem recover (w : Wire m) : digit w (read w) = w := by cases w <;> rfl

theorem original (w : Wiring m n) : bind w (data w) = w := by
  simp only [bind,data,recover]

private theorem same (w : Fin n → Wire m) (d : Fin n → Digit m) :
    count (fun i => digit (w i) (d i)) = count w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,ih (fun i => w i.succ) (fun i => d i.succ)]
    cases w 0 <;> rfl

private theorem rotations (w : Wiring m n) (d : Data m n) (j k : ℕ) :
    words (bind w d) j k = words w j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [words,words,ih]
    simp only [pairCount,bind,same]

theorem size (x : Claim) (w : Wiring m x.n) (d : Data m x.n) :
    gates x (bind w d) = gates x w ∧ rows x (bind w d) = rows x w := by
  have len : steps x (bind w d) = steps x w := rfl
  have eq : total x (bind w d) = total x w := by
    rw [total,total,len,rotations]
    simp only [bind,same]
  simp only [gates,rows,eq,len,and_self]

end
end FormalProof4FHE.HasteBoots.WhirHonestWireShape
