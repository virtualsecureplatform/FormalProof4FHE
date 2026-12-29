module
public import FormalProof4FHE.HasteBoots.HayateClean
public import Mathlib.Data.Fin.Init

@[expose] public section
/-!
# Arbitrary reversible processing of the response, including XOR

The first addition writes the answer into a clean register. Apply
the desired permutation controlled by that register and negate the
answer. The second addition returns the ancillary tape to zero.
-/
namespace FormalProof4FHE.HasteBoots.HayateXor

open HayateProfiles (Tape)
open HayateClean (Work prepare)
open HayateMixed (Registers)
open HayateRandomTape (Table)
open HayateChallenge (response)
open HayateWave (Wave)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

abbrev Action (D X R : Type) := D ⊕ X → Tape → Equiv.Perm R

variable {D X R : Type}

theorem twice (a b : InputIndexedOracle.Byte) : (a ^^^ b) ^^^ b = a := by
  rw [Fin.xor_assoc (n := 8) (k := 256) (by decide),Fin.xor_self,Fin.xor_zero]

def flip (t : Tape) : Equiv.Perm Tape where
  toFun w i := w i ^^^ t i
  invFun w i := w i ^^^ t i
  left_inv w := funext fun i => twice (w i) (t i)
  right_inv w := funext fun i => twice (w i) (t i)

def standard : Action D X (Tape × R) :=
  fun _ t => Equiv.prodCongr (flip t) (Equiv.refl R)

variable (g : Action D X R) (t : Table D X)

def answer : Equiv.Perm (Work D X R) where
  toFun z := (z.1,g z.1 (t z.1) z.2)
  invFun z := (z.1,(g z.1 (t z.1)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

def process : Equiv.Perm (Registers D X R) where
  toFun z := ((z.1.1,-z.1.2),g z.1.1 z.1.2 z.2)
  invFun z := ((z.1.1,-z.1.2),(g z.1.1 (-z.1.2)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem query (v : Wave (Work D X R)) :
    ((prepare v ∘ (response t).symm) ∘ (process g).symm) ∘ (response t).symm =
      prepare (v ∘ (answer g t).symm) := by
  funext z
  obtain ⟨⟨a,u⟩,r⟩ := z
  change (if -(u - t a) - t a = 0 then v (a,(g a (-(u - t a))).symm r) else 0) =
    (if u = 0 then v (a,(g a (t a)).symm r) else 0)
  rw [neg_sub,sub_right_comm,sub_self,zero_sub]
  by_cases hz : u = 0 <;> simp [hz]

end
end FormalProof4FHE.HasteBoots.HayateXor
