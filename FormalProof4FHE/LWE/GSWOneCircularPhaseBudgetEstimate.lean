import FormalProof4FHE.LWE.GSWOneCircularPhaseBudgetCosts

/-! # Using every overlap count in the phase estimate -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux rounds)
open PrecisionBudget (span)
open FreeSet (amount)
open PhaseTensor (totalCost)

/-! ## Overlap count and the scale of the main term -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "L" => span k
local notation "r" => rounds k
local notation "d" => aux k
local notation "m" => amount k
local notation "w" => width (FreeSet.index k)
local notation "T" => ((k+1)^amount k)
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)

def Ready (a : ℝ) := FreeSet.Ready k ∧ 10000000000*m ≤ K ∧ 1 ≤ a ∧ a^(36*m) ≤ K

def Fits (n : ℕ) := n ≤ K ∧ 2*n ≤ L*m

theorem ready {a : ℝ} (ha : 1 ≤ a) : ∀ᶠ i in atTop, Ready i a := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
  filter_upwards [FreeSet.ready,FreeSet.sparsity 10000000000,FreeSet.sparsity (c*36)]
    with i hi hv hu
  have he : span i ≤ i+1 := (Nat.log_lt_self 2 (Nat.succ_ne_zero i)).le
  refine ⟨hi,hv.trans he,ha,?_⟩
  have hp : 2^(c*(36*amount i)) ≤ i+1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by rw [← mul_assoc]; exact hu)).trans (Nat.pow_log_le_self _ (Nat.succ_ne_zero i))
  rw [pow_mul] at hp
  exact (pow_le_pow_left₀ (by linarith) hc.le _).trans (by exact_mod_cast hp)

theorem scale {a : ℝ} (hk : Ready k a) : 1 ≤ m ∧ 16 ≤ K := by
  have h : 1 ≤ m := by
    have hr := hk.1.2.1
    unfold amount
    exact Nat.mul_pos (by decide) (by positivity)
  exact ⟨h,by have := hk.2.1; omega⟩

theorem labels {n : ℕ} (hk : FreeSet.Ready k) (hn : Fits k n) : (2*n+1)^d ≤ T := by
  have hr := hk.2.1
  have hl : L + 1 ≤ 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hs : 2*n+1 ≤ (L+1)^2 := by nlinarith [hn.2,hk.2.2]
  have he : 2*n+1 ≤ 2^(12*r) := by
    refine hs.trans ((Nat.pow_le_pow_left hl 2).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2^(12*r))^d := Nat.pow_le_pow_left he _
    _ ≤ 2^(L*m) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by have := FreeSet.space k hr; omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero k)) _

theorem power {n : ℕ} (hn : Fits k n) : 4^n ≤ T := by
  calc
    _ = 2^(2*n) := by rw [pow_mul]; norm_num
    _ ≤ 2^(L*m) := Nat.pow_le_pow_right (by decide) hn.2
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero k)) _

theorem tiny (hk : FreeSet.Ready k) : 1/((K:ℝ)^m) ≤ β := by
  have hc : 2^w ≤ T := by
    have h : 2^w ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) (by omega)
    exact h.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (FreeSet.capacity k hk.2.1))
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hc)

end

/-! ## A finite bound with all projected overlap counts -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "d" => aux k
local notation "m" => amount k
local notation "b" => Nat.sqrt (k+1)
local notation "D" => (14*Nat.sqrt (k+1))
local notation "T" => ((k+1)^amount k)
local notation "q" => (1/(Nat.sqrt (k+1):ℝ))
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)

noncomputable def bill (n : ℕ) (a : ℝ) := ((K:ℕ):ℝ)*(2/a + PhaseClipping.radius)^n + 3*β

theorem ticket {a : ℝ} {n l : ℕ} (hk : Ready k a) (hn : Fits k n)
    (hl : l ≤ (2*n+1)^d) :
    PhaseTensor.bound n (2*K^4) l D (T^12) (36*m) q a ≤ bill k n a := by
  obtain ⟨hm,hK⟩ := scale k hk
  obtain ⟨hb,hh,hc⟩ := lower hK
  unfold PhaseTensor.bound PhaseTensor.extra bill
  refine add_le_add ?_ ?_
  · have hr := PhaseClipping.radius_pos
    have ha := hk.2.2.1
    unfold PhaseTensor.rate
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [Nat.cast_add,Nat.cast_one] using hk.2.2.2
  have ht : 1 ≤ ((K:ℕ):ℝ)^m := one_le_pow₀ (by exact_mod_cast Nat.succ_pos k)
  have hw : (l:ℝ) ≤ ((K:ℕ):ℝ)^m := by exact_mod_cast hl.trans (labels k hk.1 hn)
  refine (combine ht hw (many_tested hn.1 (by omega : 1 ≤ b) hh hm hk.2.1)
    (many_terms (power k hn) hc (Nat.succ_pos k)) (PhasePacking.fee_pos _ _ _ _)
    (by unfold totalCost; positivity)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa only [Nat.cast_add,Nat.cast_one] using tiny k hk.1

theorem nonnegative {a : ℝ} (ha : 1 ≤ a) (n : ℕ) : 0 ≤ bill k n a := by
  have h := PhaseClipping.radius_pos
  unfold bill
  positivity

theorem apply {a : ℝ} {n : ℕ} (hk : Ready k a) (hn : Fits k n)
    {J X : Type} [Fintype J] [Fintype X] [Nonempty X] (hl : Fintype.card J ≤ (2*n+1)^d)
    (tag : (Fin n → Fin (2*K^4)) → J)
    {x : X → Fin n → Fin (2*K^4) → Fin 4} (hx : PhasePacking.Marginal x)
    {v : J → X → Fin n → Fin (2*K^4) → ℂ} (hv : ∀ j, PhasePacking.Select x (v j))
    {f : J → X → ℂ} (hf : ∀ j t, ‖f j t‖ ≤ 1) :
    ‖𝔼 t, 𝔼 u, PhasePacking.row (v (tag u) t) (f (tag u) t) u‖ ≤ bill k n a := by
  have hb := (lower (scale k hk).2).1
  have he : 1 ≤ (b:ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hq : q ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) he |>.trans (by norm_num)
  have hd : 14 ≤ ((D:ℕ):ℝ)*q := by
    push_cast
    have hp : (0:ℝ) < b := by linarith
    field_simp
    exact le_rfl
  have hr := PhaseTensor.labeled hx (show 0 < D by positivity) (show 0 < T^12 by positivity)
    (show 0 ≤ q by positivity) hq hd hk.2.2.1 (36*m) tag hv hf
  simp only [Fintype.card_fin] at hr
  exact hr.trans (ticket k hk hn hl)

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseBudget
