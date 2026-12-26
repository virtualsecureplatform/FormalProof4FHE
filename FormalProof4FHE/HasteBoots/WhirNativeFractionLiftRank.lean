module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftPhysical

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftRank

open WhirGoldFour (K basis)
open NativeFields (Goldilocks)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirLiftSource (Rep Target Lift Pairs Rows physical merged check equation original entry expand)
open WhirPulled (Lane Vector Source lift base)
open WhirUsedSources (Bank Id source rep)
open WhirGkrTerminal (Data point)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open MatrixFold (Cube foldAll)
open NativeRootMessage (Digest)
noncomputable section

variable {m n p u : ℕ} {s : Setup} (a : Memory) (z : K)

open WhirStageAllocation (rank)
open scoped Classical

abbrev Fixed (b : Bank p) := { i : Id b // rep b i = i }

def before (b : Bank p) (k : ℕ) := ∑ i : Fixed b, if i.val.val < k then 1 else 0

theorem ordinal {α : Type} [LinearOrder α] [Fintype α] (i : α) :
    ((Fintype.orderIsoFinOfCardEq α rfl).symm i).val =
      ∑ j : α, if j < i then 1 else 0 := by
  let e := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let eq : {j : α // j < i} ≃ {j // j < e i} :=
    Equiv.subtypeEquiv e.toEquiv (fun j => (e.lt_iff_lt).symm)
  have h := Fintype.card_congr eq
  rw [Fintype.card_subtype,Fintype.card_subtype] at h
  rw [Finset.sum_boole,Nat.cast_id,h]
  rw [show Finset.univ.filter (fun x => x < e i) = Finset.Iio (e i) by ext; simp]
  exact (Fin.card_Iio (e i)).symm

theorem position (d : Data s) (i : Rep d) (j : Lane d.shape.extra) :
    (rank d (i,j)).val = j.val + (4+d.shape.extra)*before d.bank i.val.val := by
  change j.val + (4+d.shape.extra)*((Fintype.orderIsoFinOfCardEq (Rep d) rfl).symm i).val = _
  rw [ordinal]
  rfl

variable (b : Bank p)
theorem start : before b 0 = 0 := by simp [before]
theorem finish : before b b.size = Fintype.card (Fixed b) := by
  simp [before]

theorem next (i : Id b) : before b (i.val+1) =
    before b i.val + if rep b i = i then 1 else 0 := by
  let g := fun j : Fixed b => if j.val = i then (1:ℕ) else 0
  have one (j : Fixed b) : (if j.val.val < i.val+1 then 1 else 0 : ℕ) =
      (if j.val.val < i.val then 1 else 0) + g j := by
    unfold g
    have eq : j.val = i ↔ j.val.val = i.val := Fin.val_inj.symm
    simp only [eq]
    split_ifs <;> omega
  unfold before
  rw [Finset.sum_congr rfl (fun j _ => one j),Finset.sum_add_distrib]
  congr 1
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i,h⟩ : Fixed b)]
    · simp [g]
    · intro j _ ne
      exact ite_eq_right (fun e => ne (Subtype.ext e))
    · simp
  next h =>
    apply Finset.sum_eq_zero
    rintro ⟨j,hj⟩ _
    exact ite_eq_right (by change j ≠ i; intro e; subst j; exact h hj)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftRank
