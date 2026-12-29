module
public import FormalProof4FHE.HasteBoots.HayateRustSelector

@[expose] public section
/-!
# Matching algebraic draws across verifiers with different schedules
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPanel

open InputIndexedOracle (Input)
open HayateSide (Visible Space Memory bound)
open HayateDatabase (Probe cache)
open HayateFollow (Decoder follow constant)
open HayateTwoOracles (Program)
open HayateLogTransfer (observed)
open HayateFinding (rate)
open HayateProbeFinding (Rule)
open Quantum Finset
open HayateRustSelector (Detector)
open HayateExceptions (Tests loss)
open HayateHalting (Fits)
open HayateVerifier (wide wide_count)
open HayateQueryCosts (stop)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {D Y V X B J : Type} [DecidableEq D]
abbrev Slot := Fin (2^18) ⊕ Fin 6

def fee : Slot → ℝ
  | .inl _ => 1/2^294
  | .inr _ => 1/2^294 + 1/2^267

theorem fee_pos (s : Slot) : 0 ≤ fee s := by cases s <;> simp only [fee] <;> positivity

structure Panel (D Y V : Type) [DecidableEq D] [Fintype Y] where
  bill : List Bool
  tests : Tests D Y V bill
  fits : Fits bill

variable [Fintype Y] (t : Panel D Y V)

namespace Panel

def number (i : Fin t.bill.length) : Slot :=
  if h : i ∈ wide t.bill then
    .inr ⟨((Fintype.equivFin (wide t.bill)) ⟨i,h⟩).val,
      ((Fintype.equivFin (wide t.bill)) ⟨i,h⟩).isLt.trans_le (by
        rw [Fintype.card_coe,wide_count]
        exact t.fits.2)⟩
  else .inl ⟨i.val,i.isLt.trans_le t.fits.1⟩

theorem injective : Function.Injective t.number := by
  intro i j eq
  unfold number at eq
  split at eq <;> split at eq
  · rename_i hi hj
    have a := congrArg Fin.val (Sum.inr.inj eq)
    have same : (Fintype.equivFin (wide t.bill)) ⟨i,hi⟩ =
        (Fintype.equivFin (wide t.bill)) ⟨j,hj⟩ := Fin.ext a
    exact congrArg Subtype.val ((Fintype.equivFin (wide t.bill)).injective same)
  · contradiction
  · contradiction
  have a := congrArg Fin.val (Sum.inl.inj eq)
  exact Fin.ext a

theorem amount (i : Fin t.bill.length) :
    fee (t.number i) = HayateCosts.charge (wide t.bill) i := by
  unfold number HayateCosts.charge
  split <;> simp_all [fee]

variable [Nonempty D]

def silent : Rule D Y V where
  name _ := Classical.arbitrary D
  read _ _ := constant _ (fun _ => False)
  fixed _ _ _ := rfl

theorem silent_cheap {ε : ℝ} (he : 0 ≤ ε) : (silent (D := D) (Y := Y) (V := V)).cheap ε := by
  intro f x old
  refine le_trans (le_of_eq ?_) he
  apply div_eq_zero_iff.mpr
  left
  rw [Nat.cast_eq_zero,Finset.card_eq_zero]
  exact Finset.eq_empty_of_forall_notMem (fun _ mem => (Finset.mem_filter.mp mem).2)

def slot (s : Slot) : Rule D Y V :=
  if h : ∃ i, t.number i = s then t.tests.test h.choose else silent

theorem actual (i : Fin t.bill.length) : t.slot (t.number i) = t.tests.test i := by
  have h : ∃ k, t.number k = t.number i := ⟨_,rfl⟩
  rw [slot,dite_eq_left h,t.injective h.choose_spec]

theorem cheap (s : Slot) : (t.slot s).cheap (fee s) := by
  by_cases used : ∃ i, t.number i = s
  · obtain ⟨i,rfl⟩ := used
    rw [actual,amount]
    exact t.tests.price i
  rw [slot,dite_eq_right used]
  exact silent_cheap (fee_pos s)

end Panel
end
end FormalProof4FHE.HasteBoots.HayateRustPanel
