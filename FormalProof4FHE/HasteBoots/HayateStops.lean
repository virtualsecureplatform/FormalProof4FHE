module
public import FormalProof4FHE.HasteBoots.HayateOrder

@[expose] public section
/-!
# Bounding the first exceptional sampler response

A single event covers every field-vector request through 548
coefficients. A second covers the first reciprocal rejection for
any comparison table, even if the table is chosen from the allowed
rows after looking at the oracle. The public entries are at most
1021 and the row length is at most three. No later transcript or
opening has to be recovered on these exceptional paths.
-/
namespace FormalProof4FHE.HasteBoots.HayateStops

open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateTape (Word collect fraction read)
open HayateQuantumFold (scalar)
open HayateLookup (Rows rejected)
open WhirAuxLinear (combine)
open NativeFields (goldilocksModulus)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

theorem larger {f n m : ℕ} {v : Fin f → Word} (le : n ≤ m) (fail : collect f n v = none) :
    collect f m v = none := by
  induction f generalizing m n with
  | zero =>
    cases n with
    | zero => simp [collect] at fail
    | succ n => cases m with
      | zero => omega
      | succ m => rfl
  | succ f ih =>
    cases n with
    | zero => simp [collect] at fail
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [collect] at fail ⊢
        cases h : NativeFieldVectorFresh.candidate goldilocksModulus (v 0) with
        | none =>
          rw [h] at fail
          exact ih le fail
        | some x =>
          simp only [h,Option.map_eq_none_iff] at fail
          exact Option.map_eq_none_iff.mpr (ih (Nat.le_of_succ_le_succ le) fail)

def short (raw : Tape) := read 548 raw = none

theorem shortage {n : ℕ} {raw : Tape} (le : n ≤ 548) (fail : read n raw = none) :
    short raw := larger le fail

theorem short_rate : fraction short ≤ 1/(2:ℝ)^320 := by
  have h := HayateCoins.cost (n := 548) le_rfl (fun _ => False)
  have eq : HayateCoins.drawVec (n := 548) (fun _ => False) = short := by
    funext raw
    unfold HayateCoins.drawVec short
    cases read 548 raw <;> simp
  rw [eq] at h
  simpa only [fraction,HayateFiatShamir.rate,Finset.filter_false,Finset.card_empty,Nat.cast_zero,
    zero_div,add_zero] using h

def value (z : K) {n : ℕ} (r : Fin n → Fin 1025) : K := -combine (fun i => ((r i).val : K)) z

def choices (z : K) (n : ℕ) : K → Prop := fun y => ∃ r : Fin n → Fin 1025, y = value z r

def count {A : Type} [Fintype A] (p : A → Prop) : ℕ := (univ.filter p).card

theorem counted {A B : Type} [Fintype A] [Fintype B] (f : A → B)
    (p : B → Prop) (h : ∀ y, p y → ∃ a, y = f a) : count p ≤ Fintype.card A := by
  unfold count
  refine (card_le_card ?_).trans ((card_image_le (f := f) (s := univ)).trans card_univ.le)
  intro y hy
  obtain ⟨a,e⟩ := h y (mem_filter.mp hy).2
  exact mem_image.mpr ⟨a,mem_univ a,e.symm⟩

theorem size (z : K) (n : ℕ) : count (choices z n) ≤ 1025^n := by
  have h := counted (value (n := n) z) (choices z n) (fun _ h => h)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  exact h

def cancels (z y : K) := y = 0 ∨ choices z 1 y ∨ choices z 2 y ∨ choices z 3 y

theorem union {A : Type} [Fintype A] (l r : A → Prop)
    {a b : ℕ} (ha : count l ≤ a) (hb : count r ≤ b) :
    count (fun y => l y ∨ r y) ≤ a+b :=
  (HayateSumcheck.either_le (fun y => l y ∨ r y) l r (fun _ h => h)).trans (Nat.add_le_add ha hb)

theorem single {A : Type} [Fintype A] (x : A) : count (fun y => y = x) ≤ 1 := by
  unfold count
  refine card_le_one.mpr ?_
  intro a ha b hb
  exact ((mem_filter.mp ha).2 : a = x).trans ((mem_filter.mp hb).2 : b = x).symm

theorem cancel_count (z : K) : count (cancels z) ≤ 2^31 := by
  have last := union (choices z 2) (choices z 3) (size z 2) (size z 3)
  have rest := union (choices z 1) _ (size z 1) last
  exact (union (fun y => y = 0) _ (single 0) rest).trans (by decide)

def small (x : K) := ∃ n : Fin 1025, x = (n.val : K)

theorem cancel {d m : ℕ} {T : Rows K m d} {z y : K} (cols : d ≤ 2)
    (legal : ∀ i j, small (T i j)) (h : rejected T z y) : cancels z y := by
  rcases h with rfl|⟨i,hi⟩
  · exact Or.inl rfl
  choose a ha using legal i
  have eq : T i = fun j => ((a j).val : K) := funext ha
  rw [eq] at hi
  have mem : choices z (d+1) y := ⟨a,eq_neg_of_add_eq_zero_left hi⟩
  right
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl
  · exact Or.inl mem
  · exact Or.inr (Or.inl mem)
  exact Or.inr (Or.inr mem)

def stop (z : K) (raw : Tape) := short raw ∨ HayateChecks.draw (cancels z) raw

theorem reciprocal {d m : ℕ} {T : Rows K m d} {z : K} {raw : Tape} (cols : d ≤ 2)
    (legal : ∀ i j, small (T i j)) (h : rejected T z (scalar raw)) : stop z raw := by
  right
  unfold scalar at h
  unfold HayateChecks.draw
  cases eq : HayateTape.sextic raw with
  | none => trivial
  | some y =>
    rw [eq] at h
    exact cancel cols legal h

theorem rate (z : K) : fraction (stop z) ≤ 1/(2:ℝ)^318 := by
  have small : fraction (cancels z) ≤ (2:ℝ)^31 / 2^383 := by
    simp only [fraction,HayateFiatShamir.rate]
    gcongr
    · exact_mod_cast cancel_count z
    · exact_mod_cast HayateGoldSix.size.1.le
  have h : fraction (stop z) ≤ fraction short + fraction (HayateChecks.draw (cancels z)) := by
    simp only [fraction,HayateFiatShamir.rate,← add_div]
    gcongr
    exact_mod_cast HayateSumcheck.either_le _ _ _ (fun _ h => h)
  exact h.trans ((add_le_add short_rate
    ((HayateTape.risk (by decide : 17 ≤ 576) (cancels z)).trans (add_le_add le_rfl small))).trans
    (by norm_num))

end
end FormalProof4FHE.HasteBoots.HayateStops
