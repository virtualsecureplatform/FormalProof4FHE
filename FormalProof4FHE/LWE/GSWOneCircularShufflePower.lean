import FormalProof4FHE.LWE.GSWOneCircularShuffleObserver

/-! # Multiplicative attenuation under independent shuffles -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction Extrapolate Sides

theorem unique {n : ℕ} (F g : Groups n → ℝ) (u : ℝ)
    (he : ∀ R, u * F R = ∑ A, g A * monomialAt A R) (A : Groups n) :
    u * coeff F A = g A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have h := he A
    simp only [monomialAt, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h
    have hs : Finset.univ.filter (fun B ↦ B ⊆ A) = A.powerset := by ext; simp
    rw [hs, ← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl A))] at h
    have hi (B : ↥(A.powerset.erase A)) : u * coeff F B.val = g B.val := by
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp B.property
      exact ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hm,hne⟩)
    rw [coeff, mul_sub, h, Finset.mul_sum]
    simp_rw [hi]
    rw [Finset.sum_attach]
    ring

variable {q d b m : ℕ} [NeZero q] (e : Layouts d b m)
  (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (r : ℕ)

local notation "Rows" => Groups (d.choose 2)
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "C" => coeff (Color.value a χ K)
local notation "L" => ((factor r : ℝ)^2)

theorem keep_coeff (R A : Rows) :
    coeff (Color.value a χ (keep a K R)) A = C A * monomialAt A R := by
  rw [← one_mul (coeff _ A)]
  apply unique _ (fun B ↦ C B * monomialAt B R)
  intro T
  rw [one_mul, intersect, Interaction.expand (Color.value a χ K) (T ∩ R)]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  simp only [monomialAt, Finset.subset_inter_iff]
  split_ifs <;> simp_all

theorem next_coeff (hn : 1*r^2 ≤ b) (A : Rows) :
    L * coeff (Color.value a χ (next e a K r)) A = C A * weight b m r A := by
  apply unique _ (fun B ↦ C B * weight b m r B)
  intro R
  rw [next_delta e a χ K r hn, expansion]
  exact Finset.sum_congr rfl fun B _ ↦ by rw [keep_coeff, mul_right_comm]

def iterate : ℕ → Raw → ProbComp Bool
  | 0 => K
  | n+1 => next e a (iterate n) r

theorem power_coeff (hn : 1*r^2 ≤ b) (n : ℕ) (A : Rows) :
    L^n * coeff (Color.value a χ (iterate e a K r n)) A = C A * weight b m r A ^ n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate, pow_succ, mul_assoc, next_coeff e a χ _ r hn, ← mul_assoc, ih, pow_succ, mul_assoc]

noncomputable def moment (b m r n : ℕ) (f : Groups (d.choose 2) → ℝ) :=
  ∑ A, f A * weight b m r A ^ n

theorem moment_eq (hn : 1*r^2 ≤ b) (n : ℕ) :
    L^n * Color.value a χ (iterate e a K r n) Finset.univ = moment b m r n C := by
  rw [Interaction.expand (Color.value a χ (iterate e a K r n)) Finset.univ, Finset.mul_sum]
  simp only [monomialAt, Finset.subset_univ, ite_true, mul_one, power_coeff e a χ K r hn, moment]

theorem step_delta (hn : 1*r^2 ≤ b) (n : ℕ) :
    moment b m r (n+1) C - moment b m r n C =
      L^(n+1) * delta (LearningWithErrors.distr (binary m (d.choose 2) χ))
        (LearningWithErrors.uniformDistr (binary m (d.choose 2) χ))
        (test e a (iterate e a K r n) r) := by
  rw [pow_succ, mul_assoc, Shuffle.identity e a χ _ r hn, mul_sub,
    moment_eq e a χ K r hn, expansion, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [← mul_assoc, power_coeff e a χ K r hn, pow_succ, mul_assoc]

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
