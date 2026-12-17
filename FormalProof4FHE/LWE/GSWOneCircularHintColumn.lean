import FormalProof4FHE.LWE.GSWOneCircularHintMultiplier

/-! # A common exact column chosen after seeing the helper equations -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Equation
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product

abbrev Input (k m : ℕ) := BatchTranscript (ZMod (modulus k)) (dimension k) m
abbrev Search (k m : ℕ) := Fin m → ℤ → Input k m →
  Fin (dimension k) → Fin (dimension k) → Certificate (dimension k) m

variable {r : ℕ → ℕ} [∀ k, NeZero (r k)] (H : ∀ k, Search k (r k))

abbrev Picks (r : ℕ → ℕ) (k : ℕ) := Fin (r k) × Hint.Index k

namespace Shared

variable (F : ∀ k, Fin (r k) → ℤ → Builder (modulus k) (dimension k) (r k))
  (A : ∀ k, Fin (r k) → ℤ → Input k (r k) → Fin (dimension k) → Fin (dimension k) → Prop)

def build (k : ℕ) (p : Picks r k) : Builder (modulus k) (dimension k) (r k) :=
  fun X ↦ F k p.1 (guess p.1 (narrowPrecision k) p.2 X) X

def family (k : ℕ) (p : Picks r k) : Plan k (r k) :=
  compiler (native k) (publicSamples k) (levelAt k) (build F k p)

def succeeds (k : ℕ) (x : (Fin (dimension k) → Bool) × Input k (r k)) :=
  ∃ l, ∀ i j, i ≠ j → A k l (Fraction.lin x.1 x.2 l) x.2 i j

noncomputable def chance (k : ℕ) :=
  Pr[succeeds A k | Pair.instanceDraw (dimension k) (r k) (narrow k)].toReal

def Sound : Prop :=
  ∀ k l s X i j, (∀ a, (Carry.error s X a).natAbs ≤ narrowPrecision k) →
    A k l (Fraction.lin s X l) X i j →
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s)
      (F k l (Fraction.lin s X l) X i j) +
      2^levelAt k * GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s j)).natAbs ≤ precision k

omit [∀ k, NeZero (r k)] in
theorem success_le (hsound : Sound F A) (k : ℕ) (hk : Ready k) :
    chance A k ≤ mass (r := r) (I := Picks r) (family F) k := by
  let S := tapes (narrow k) (dimension k) (r k) (count k)
  let B := fun p ↦ miss (native k) (publicSamples k) (levelAt k) (build F k p) (precision k)
  have hu : Pr[fun t ↦ ∃ p, ¬ B p t | S].toReal ≤ mass (r := r) (I := Picks r) (family F) k := by
    refine (Hint.union S B).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    exact sub_le_sub_left (ENNReal.toReal_mono probEvent_ne_top
      (failure_le (native k) (publicSamples k) (levelAt k) (build F k p) (precision k)
        (narrowPrecision k) rfl (stretch hk) (narrow k) (narrow_support_bound k))) _
  have hh := probEvent_congr' (p := succeeds A k) (q := succeeds A k) (fun _ _ ↦ Iff.rfl)
    (Pair.project_law (Equiv.refl (Fin (dimension k))) (narrow k) (r k) (count k))
  rw [probEvent_map] at hh
  unfold chance
  rw [← hh]
  refine le_trans (ENNReal.toReal_mono probEvent_ne_top ?_) hu
  apply probEvent_mono
  intro t ht hs
  change succeeds A k (t.1,t.2.1) at hs
  obtain ⟨l,hl⟩ := hs
  obtain ⟨b,hb⟩ := present l (narrowPrecision k) (narrow k) (narrow_support_bound k) t ht
  refine ⟨(l,b), ?_⟩
  rintro ⟨i,j,hij,hf⟩
  have he (a : Fin (r k)) : (Carry.error t.1 t.2.1 a).natAbs ≤ narrowPrecision k := by
    simp only [tapes, aux, bind_assoc, pure_bind, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨s, _, A, _, e, he, f, _, rfl⟩ := ht
    simp only [Carry.error, Pi.add_apply, add_sub_cancel_left]
    exact narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he a)
  apply Nat.not_lt_of_ge (hsound k l t.1 t.2.1 i j he (hl i j hij))
  simpa only [build, hb] using hf

theorem circular_of_column (hsound : Sound F A) (P R : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hr : ∀ᶠ k in Filter.atTop, r k ≤ R.eval k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * chance A k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := r) (I := Picks r) (family F) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Hint.circular (r := r) (I := Picks r) (family F) (R*penalty*P) D ?_ hz hc
  filter_upwards [hr, hp, eventually_ready] with k h hk ht
  have hs := hk.trans (mul_le_mul_of_nonneg_left (success_le F A hsound k ht) (Nat.cast_nonneg _))
  have hb : Fintype.card (Picks r k) ≤ R.eval k * penalty.eval k := by
    unfold Picks
    rw [Fintype.card_prod, Fintype.card_fin, penalty_eval]
    exact Nat.mul_le_mul h (by omega)
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Nat.cast_mul, mul_assoc]
  exact le_trans (Nat.cast_le.mpr hb) (le_mul_of_one_le_right (Nat.cast_nonneg _) hs)

end Shared

def build (k : ℕ) (p : Picks r k) : Builder (modulus k) (dimension k) (r k) :=
  fun X i j ↦
    let z := guess p.1 (narrowPrecision k) p.2 X
    Mixed.output X (substitute (H k p.1 z X i j) z)

def family (k : ℕ) (p : Picks r k) : Plan k (r k) :=
  compiler (native k) (publicSamples k) (levelAt k) (build H k p)

def succeeds (k : ℕ) (x : (Fin (dimension k) → Bool) × Input k (r k)) :=
  ∃ l, ∀ i j, i ≠ j →
    Valid l x.2 (H k l (Fraction.lin x.1 x.2 l) x.2 i j) i j (2^levelAt k)
      (narrowPrecision k) (precision k)

noncomputable def chance (k : ℕ) :=
  Pr[succeeds H k | Pair.instanceDraw (dimension k) (r k) (narrow k)].toReal

def useColumn (k : ℕ) (l : Fin (r k)) (z : ℤ) : Builder (modulus k) (dimension k) (r k) :=
  fun X i j ↦ Mixed.output X (substitute (H k l z X i j) z)

def check (k : ℕ) (l : Fin (r k)) (z : ℤ) (X : Input k (r k)) (i j : Fin (dimension k)) :=
  Valid l X (H k l z X i j) i j (2^levelAt k) (narrowPrecision k) (precision k)

omit [∀ k, NeZero (r k)] in
theorem sound : Shared.Sound (r := r) (useColumn H) (check H) := by
  intro k l s X i j he hp
  have h := correct l s X _ i j (2^levelAt k) _ (precision k) he hp
  simpa only [useColumn, Nat.cast_pow, Nat.cast_ofNat] using h

omit [∀ k, NeZero (r k)] in
theorem success_le (k : ℕ) (hk : Ready k) :
    chance H k ≤ mass (r := r) (I := Picks r) (family H) k := by
  exact Shared.success_le (r := r) (useColumn H) (check H) (sound H) k hk

theorem circular_of_column (P R : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hr : ∀ᶠ k in Filter.atTop, r k ≤ R.eval k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * chance H k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := r) (I := Picks r) (family H) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  exact Shared.circular_of_column (r := r) (useColumn H) (check H) (sound H) P R D hr hp hz hc

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Equation
