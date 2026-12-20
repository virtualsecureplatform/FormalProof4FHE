module
public import FormalProof4FHE.TFHE.PBSPinnedLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Hybrid (Registers)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
variable {ι : Type} (P : ι → ℕ)
open scoped Classical

def actual (x : Hybrid.Base n) (V : SwitchMasks) :=
  replay t x.1 (Hybrid.input bits x) (fun _ => none) os V

/-- A genuine miss, with earlier gates within radius and the explicit
initial key and input exclusions handled by the existing guard cost. -/
def first (x : Hybrid.Base n) (V : SwitchMasks) :=
  Occupancy.admit t d bits os o x V ∧
    Occupancy.miss t d bits os o x (Occupancy.current t bits os o x V)

theorem trouble_of_first (x : Hybrid.Base n) (V : SwitchMasks) (hd : 42 ≤ d)
    (h : first t d bits os o x V) :
    trouble t d x.1 bits os o (actual t bits os x V).regs
      (frameAt t x.1 o (actual t bits os x V) V) := by
  unfold trouble frameAt actual
  simp only [real]
  have h₁ := Occupancy.live t d bits os o x hd h.1
  obtain ⟨ha,hb⟩ := not_or.mp h.1.1
  obtain ⟨hl,hr⟩ := not_or.mp hb
  refine or_iff_not_imp_left.mpr fun hi => ⟨not_not.mp ha,not_not.mp hi,?_,?_,h.2⟩
  · exact Hybrid.read_close d bits os x h₁ _ hl
  exact Hybrid.read_close d bits os x h₁ _ hr

def cost (ι : Type) [Fintype ι] : ℝ := 2048 ^ Fintype.card ι

theorem first_cost [Fintype ι] (x : Hybrid.Base n) (hd : 42 ≤ d) :
    (𝔼 V, flag (first t d bits os o x V ∧ passes os o P (actual t bits os x V))) ≤
      cost ι * target t d bits os o x := by
  refine le_trans (Finset.expect_le_expect fun V _ =>
    monoFlag fun h => show incident t d x.1 bits os o P (actual t bits os x V) V from
      ⟨h.2,trouble_of_first t d bits os o x V hd h.1⟩) ?_
  refine le_trans (pin t x.1 (Hybrid.input bits x) os (fun _ => none) P
    (fun b V => flag (incident t d x.1 bits os o P b V)) (fun _ _ => flag_nonneg _)) ?_
  refine le_trans (Finset.sum_le_sum fun g _ => compare t d bits os o P _
    (supported_patch P (fun _ => none) g) x) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,cost,le_refl]
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
