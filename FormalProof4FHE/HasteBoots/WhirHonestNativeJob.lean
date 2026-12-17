module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeAllocation

@[expose] public section
/-! Build both GKR chains and allocate the stage slots and the blank PBS region. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeJob
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeAllocation (left right gates equations mult chain region small targets)
open WhirGateLayout (Circuit)
open WhirGkrTerminal (Data)
open WhirGkrCircuit (Plan)
open WhirTerminalMachine (Job)
open WhirStageAllocation (Space rightSlot)
open WhirTerminalWire (Message)
open WhirLookupRegistration (Setup)
open WhirLiftSource (Target)
noncomputable section

def blank : Circuit equations gates 11 where
  equations := fun _ => (WhirAuxBuilder.constant (m := gates) 0).row
  gates := fun i => ⟨⟨0,[]⟩,⟨0,[]⟩,4*i.val⟩
  gm := 28000
  padded := by decide
  capacity := by decide
  allocation := by decide
  aux := fun _ _ h => (List.not_mem_nil h).elim
  gate := fun _ _ h => (List.not_mem_nil h).elim
  a := fun _ _ h => (List.not_mem_nil h).elim
  b := fun _ _ h => (List.not_mem_nil h).elim
  mask := fun i => by
    change 4*i.val + 4 ≤ 32264
    have h : i.val < 1745 := i.isLt
    omega

theorem size {s : Setup} (d : Data s) : d.bank.size < 2^64 := by
  have h := d.bank.fit
  rw [show WhirStageWeights.usable = 32264 by decide] at h
  have := Nat.mul_le_mul_left d.bank.size (Nat.le_add_right 4 d.shape.extra)
  omega

def terminal {s : Setup} (d : Data s) : Message d :=
  ⟨⟨d.bank.size,size d,Fin.castLEOrderEmb le_rfl⟩,fun _ _ => false,fun _ => ⟨0,0⟩⟩

variable {b : Tables brSizes} {z : Tables ksSizes} (x : Data (br b)) (y : Data (ks z))

theorem leftEnd : mult x 0 + 1 + Fintype.card (Target x) < 2^18 := by
  have h := small x 0 (left b).entries (left b).layers
  have t := targets x
  omega

theorem rightEnd : mult y (2^18) + 1 + Fintype.card (Target y) < 2^20 := by
  have h := small y (2^18) (right z).entries (right z).layers
  have t := targets y
  omega

def plan : Plan (br b) (ks z) equations gates 11 where
  template := blank
  left := chain x 0 0 (left b)
  right := chain y (2^18) 1170 (right z)
  claims := 0
  gates := by
    change 0 + 5*WhirLookupLayout.slots (br b).keys +
      3*(20*WhirLookupLayout.slots (br b).keys) ≤ 1170
    rw [show WhirLookupLayout.slots (br b).keys = 18 from WhirHonestNativeLookup.count b]
  equations := by
    change mult x 0 < 2^18
    have := leftEnd x
    omega

def job : Job (br b) (ks z) equations gates 11 :=
  ⟨⟨plan x y,⟨x,region x _ _ (left b)⟩,⟨y,region y _ _ (right z)⟩⟩,terminal x,terminal y⟩

def space : Space (job x y) :=
  ⟨mult x 0 + 1,mult y (2^18) + 1,Nat.lt_succ_self _,Nat.lt_succ_self _,
    leftEnd x,(rightEnd y).trans (by decide)⟩

theorem last : (rightSlot (job x y) (space x y)).val < 2^20 := rightEnd y

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeJob
