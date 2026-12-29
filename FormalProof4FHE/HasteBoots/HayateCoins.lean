module
public import FormalProof4FHE.HasteBoots.HayateCosts

@[expose] public section
/-!
# Nonempty prime-vector requests and the two shared-key folds

A field request with at least six coordinates has more than 383 bits
of support under the uniform law conditional on completion. A single
576-word prefix suffices for up to 548 requested coordinates with
the stated shortage bound. Both shared-key folds use one vector of
six base-field challenges, rather than six separate oracle inputs.
-/
namespace FormalProof4FHE.HasteBoots.HayateCoins

open HayateProfiles (Tape)
open HayateChecks HayateCosts HayateTape
open HayateFiatShamir (rate)
open NativeFields Protocol16VirtualAndQromSecurity
open BudgetedUniformSequence (completion)
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

abbrev Vector (n : ℕ) := Fin n → Goldilocks

def drawVec {n : ℕ} (bad : Vector n → Prop) (raw : Tape) :=
  (HayateTape.read n raw).elim True bad

def vector (n : ℕ) (raw : Tape) := (HayateTape.read n raw).getD 0

theorem card {n : ℕ} (lower : 6 ≤ n) :
    2^383 < Fintype.card (Vector n) := by
  rw [Fintype.card_fun, Fintype.card_fin, goldilocks_card]
  exact lt_of_lt_of_le (by decide +kernel : 2^383 < goldilocksModulus^6)
    (Nat.pow_le_pow_right (by decide) lower)

theorem atom {n : ℕ} (lower : 6 ≤ n) (y : Vector n) :
    fraction (fun raw : Tape => HayateTape.read n raw = some y) ≤
      (completion step 576 n).toReal * (1/(2:ℝ)^383) := by
  have law := prime_law 576 n (· = y)
  have eq : (fun raw : Tape => HayateTape.read n raw = some y) =
      (fun raw : Tape => (HayateTape.read n raw).elim False (· = y)) := by
    funext raw
    cases HayateTape.read n raw <;> simp
  rw [eq,law]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [fraction,rate,filter_eq',mem_univ,↓reduceIte,card_singleton,Nat.cast_one]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (card lower).le)

theorem cost {n : ℕ} (upper : n ≤ 548) (bad : Vector n → Prop) :
    fraction (drawVec bad) ≤ 1/(2:ℝ)^320 + fraction bad :=
  (suspended (HayateTape.read n) (prime_law 576 n) bad).trans
    (add_le_add_left (excess_le (by omega)) _)

theorem avoid {log : Log} (safe : Safe log) {n : ℕ} {raw : Tape} {bad : Vector n → Prop}
    (seen : log raw (drawVec bad)) : ¬ bad (vector n raw) := by
  have h := safe _ _ seen
  unfold drawVec at h
  unfold vector
  cases he : HayateTape.read n raw <;> simp_all

variable {I : Type} {g : ℕ}

structure Fold (g : ℕ) (I : Type) where
  pos : 0 < g
  size : g ≤ 1024
  residual : I → Polynomial Goldilocks
  degree : ∀ i, (residual i).natDegree ≤ g-1

namespace Fold
variable (p : Fold g I)

def equations (v : Vector 6) :=
  ∀ i j, (∑ k ∈ range g, (p.residual i).coeff k * v j ^ k) = 0

def valid := ∀ i, p.residual i = 0

def bad (v : Vector 6) := ¬ p.valid ∧ p.equations v

private theorem cast_bound {m n : ℕ}
    (h : (m : ℚ) / n ≤ 1 / ((2^324 : ℕ) : ℚ)) :
    (m : ℝ) / n ≤ 1 / (2:ℝ)^324 := by
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  norm_num at hr ⊢
  exact hr

private theorem from_rat {Y : Type} [Fintype Y] {b : Y → Prop} [DecidablePred b]
    (q : ((univ.filter b).card : ℚ) / Fintype.card Y ≤ 1 / ((2^324 : ℕ) : ℚ))
    (c : Y → Prop) (same : ∀ v, b v ↔ c v) : fraction c ≤ 1 / (2:ℝ)^324 := by
  have h := cast_bound q
  have e : univ.filter b = univ.filter c := by ext v; simp [same v]
  rw [e] at h
  exact h

theorem rate_le : fraction p.bad ≤ 1/(2:ℝ)^324 := by
  have h := sharedKeyFold_bad_transition (draws := 6) p.pos p.residual p.degree
    (fun _ : Unit => True)
  simp only [true_and,exists_const, goldilocks_card] at h
  have q := h.trans (epsSharedKeyFold6_le_pow324 p.size)
  exact from_rat q p.bad (fun _ => Iff.rfl)

theorem small : light (drawVec p.bad) :=
  (cost (by decide) p.bad).trans ((add_le_add le_rfl p.rate_le).trans (by norm_num))

def test : Test :=
  ⟨drawVec p.bad, le_trans p.small (by norm_num)⟩

theorem recover {log : Log} (safe : Safe log) {raw : Tape} (seen : log raw p.test.bad)
    (pass : p.equations (vector 6 raw)) : p.valid := by
  by_contra no
  exact avoid safe (bad := p.bad) seen ⟨no,pass⟩

end Fold

end
end FormalProof4FHE.HasteBoots.HayateCoins
