module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeLookup

@[expose] public section
/-! Bound projection, alias, and stage allocations and choose disjoint equation ranges. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeAllocation
open WhirLookupRegistration (Setup)
open WhirGkrTerminal (Data)
open WhirLookupLayout (slots)
open WhirUsedSources (Bank Id arity count)
open WhirLiftSource (Target Rep)
open WhirStageWeights (usable)
open WhirGkrLayout (Chain)
open WhirTopCircuit (Stage)
open WhirHonestNativeLookup (br ks Tables brSizes ksSizes)
open Finset
noncomputable section

theorem aliases {p : ℕ} (a : Bank p) : count a ≤ 64528 := by
  have le (i : Id a) : arity a i ≤ 2*(4+p) := by
    unfold arity
    split <;> omega
  have h := a.fit
  rw [show usable = 32264 by decide] at h
  refine (sum_le_sum (s := univ) (fun i _ => le i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_left_comm]
  omega

theorem targets {s : Setup} (d : Data s) : Fintype.card (Target d) ≤ 32264 := by
  have h := d.bank.fit
  rw [show usable = 32264 by decide] at h
  have le := Fintype.card_le_of_injective (fun i : Rep d => i.val) Subtype.val_injective
  rw [Fintype.card_fin] at le
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ le).trans (by omega)

abbrev equations := 2^22
abbrev gates := 1744

variable {s : Setup} (d : Data s) (off gate : ℕ)

def mult := off + 3*slots s.keys + 2*s.layers + WhirGkrTerminal.size d

theorem small (n : slots s.keys ≤ 18) (layers : s.layers ≤ 20) :
    mult d off ≤ off + 64658 := by
  have := aliases d.bank
  unfold mult WhirGkrTerminal.size
  omega

structure Limits (off gate : ℕ) (s : Setup) : Prop where
  first : off ≤ 2^18
  fit : gate + 5*slots s.keys + 3*(s.layers*slots s.keys) ≤ gates + 1
  space : WhirGkrTerminal.start s ≤ usable
  entries : slots s.keys ≤ 18
  layers : s.layers ≤ 20

def chain (h : Limits (s := s) off gate) : Chain s equations gates :=
  let loc : WhirTopFraction.Placement s equations gates :=
    ⟨gate,off,(Nat.le_add_right ..).trans h.fit,
      (Nat.add_le_add h.first (Nat.mul_le_mul_left 3 h.entries)).trans (by decide),
      (Nat.le_add_right ..).trans h.space⟩
  let pos : Fin equations := ⟨mult d off,lt_of_le_of_lt
    ((small d off h.entries h.layers).trans (Nat.add_le_add_right h.first 64658)) (by decide)⟩
  let stage : Stage s equations gates :=
    ⟨⟨0,0,0,0⟩,fun _ => (0,1),0,loc,pos,(Nat.le_add_right ..).trans (Nat.le_add_right ..)⟩
  ⟨stage,0,0,fun _ => ⟨0,0,0,0,0⟩,h.fit,h.space,Nat.le_add_right ..⟩

theorem region (h : Limits (s := s) off gate) :
    WhirTerminalCircuit.beginAt (chain d off gate h) + WhirGkrTerminal.size d =
      (chain d off gate h).stage.mult.val := rfl

variable (b : Tables brSizes) (z : Tables ksSizes)

theorem left : Limits (s := br b) 0 0 := by
  have n : slots (br b).keys = 18 := WhirHonestNativeLookup.count b
  refine ⟨by decide,?_,?_,n.le,le_rfl⟩
  · rw [n]
    exact show 0 + 5*18 + 3*(20*18) ≤ 1744+1 by decide
  · exact (WhirHonestNativeLookup.split b (fun _ _ => [])).trans (show 21504 ≤ usable by decide)

theorem right : Limits (s := ks z) (2^18) 1170 := by
  have n : slots (ks z).keys = 13 := WhirHonestNativeLookup.count z
  refine ⟨le_rfl,?_,(WhirHonestNativeLookup.endAt z).trans (by decide),
    n.le.trans (by decide),show 10 ≤ (20 : ℕ) by decide⟩
  rw [n]
  exact show 1170 + 5*13 + 3*(10*13) ≤ 1744+1 by decide

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeAllocation
