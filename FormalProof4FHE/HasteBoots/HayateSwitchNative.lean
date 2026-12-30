module
public import FormalProof4FHE.HasteBoots.HayateSwitchBase
public import FormalProof4FHE.HasteBoots.HayateSwitchGold

@[expose] public section
/-! Interactive soundness for arbitrary projected switching and rotation strategies over the native sextic. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign Plan Route

variable {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}

theorem basis_one : HayateGoldSix.basis 0 = 1 := by
  rw [HayateGoldSix.basis_power,Fin.val_zero,pow_zero]


def Secure (s : Route (plan (E := Ext) g a i)) (n : ℕ) :=
  ∀ (y : BaseWord i) (w : Input i → Ext) (v : Bits (depth i) → Ext),
    ¬ BaseClaim g a i y w v → ∀ u : s.Opening,
      Bounded (2^268) n (s.verify (embed Ext y) w v u)

theorem certified {s : Route (plan (E := Ext) g a i)}
    (ok : Good g a) (legal : s.Legal (2^268)) :
    Secure s (s.cost + (plan (E := Ext) g a i).d + 1) := by
  intro y w v wrong u
  exact opening_sound legal (fun h => wrong (base_pull HayateGoldSix.basis basis_one order ok h)) u

def Both (g : Fin 6 → Goldilocks) (a : Setup) :=
  Good g a ∧ Secure (switching g a) 8 ∧ Secure (rotation g a) 25

theorem native (ok : Good g a) : Both g a := by
  have h := both_legal g a order HayateGoldSix.basis ok
  exact ⟨ok,certified ok h.1,certified ok h.2⟩

theorem joint_native : setupBound (Both roots) :=
  setup_mono gold_setup fun _ => native

theorem checked_native (g : Fin 6 → Goldilocks)
    (checked : ∀ i, g i ^ (2 ^ halfBits i) = -1) : setupBound (Both g) :=
  setup_mono (checked_setup g checked) fun _ => native

theorem weighted {s : Route (plan (E := Ext) g a i)} {n : ℕ}
    (ok : Good g a) (secure : Secure s n) (b : BaseTable i) (w : Input i → Ext)
    (v : Bits (depth i) → Ext) (wrong : targets w (embed Ext b) ≠ v)
    (u : s.Opening) :
    (s.verify (embed Ext (baseWord g a i b)) w v u).prob * 2^268 ≤ n := by
  have bound := secure (baseWord g a i b) w v (fun h => wrong (exact_base ok b h)) u
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using bound.sound


end
end FormalProof4FHE.HasteBoots.HayateSwitch
