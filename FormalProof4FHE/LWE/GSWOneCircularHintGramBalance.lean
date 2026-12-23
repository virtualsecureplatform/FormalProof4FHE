import FormalProof4FHE.LWE.GSWOneCircularHintGramMoment
import FormalProof4FHE.LWE.GSWOneCircularMixedPacked

/-! # Exact optimization of the fourth-moment certificate at fixed mixed coefficients -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Balance
open Mixed Mixed.Normal Fraction

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (u v : Fin n) (W : ℕ)

def balanced : Witness n r :=
  let C := finish X D u v W
  ⟨{ C.quad with skew := fun i j ↦
      C.quad.skew i j + pairError X D u v W i j / 2 }, D.B⟩

def split (z : ℤ) := (z - z / 2)^2 + (z / 2)^2

theorem least (z a b : ℤ) (h : z.natAbs ≤ a.natAbs + b.natAbs) :
    split z ≤ a^2 + b^2 := by
  have hz : z^2 ≤ (|a| + |b|)^2 := by
    rw [← sq_abs z, ← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact pow_le_pow_left₀ (by positivity) (by omega) _
  have ht : (z - 2 * (z / 2))^2 ≤ 1 := by
    have : z - 2 * (z / 2) = 0 ∨ z - 2 * (z / 2) = 1 := by omega
    rcases this with h|h <;> rw [h] <;> decide
  have hs := sq_nonneg (|a| - |b|)
  have hm : 2 * split z ≤ 2 * (a^2 + b^2) + 1 := by
    unfold split
    nlinarith only [hz,ht,hs,sq_abs a,sq_abs b]
  omega

theorem entry (i j : Fin n) :
    residual X (balanced X D u v W) u v W i j =
      pairError X D u v W i j - pairError X D u v W i j / 2 +
        pairError X D u v W j i / 2 := by
  have h := exact_residual X D u v W i j
  unfold Mixed.residual Fraction.delta at h
  simp only [balanced, Mixed.residual, Fraction.delta]
  change _ - _ - _ - (_ - _) - _ + (q:ℤ) * (∑ a,
    (finish X D u v W).B i a * Carry.lift (X.1 j a)) = _
  linear_combination h

theorem diagonal (i : Fin n) :
    residual X (balanced X D u v W) u v W i i = 0 := by
  simp [entry, pairError]

theorem pair_energy (i j : Fin n) (h : i < j) :
    (residual X (balanced X D u v W) u v W i j)^2 +
      (residual X (balanced X D u v W) u v W j i)^2 =
      split (pairError X D u v W i j) := by
  have hz : pairError X D u v W j i = 0 := ite_eq_right (not_lt.mpr h.le)
  simp only [entry,hz,Int.zero_ediv,sub_zero,zero_add,add_zero,split]

theorem minimal_energy (C : Witness n r) :
    energy (residual X (balanced X (forget C) u v W) u v W) ≤
      energy (residual X C u v W) := by
  let f := fun i j ↦ (residual X (balanced X (forget C) u v W) u v W i j)^2
  let g := fun i j ↦ (residual X C u v W i j)^2
  have hp (i j : Fin n) (h : i < j) : f i j + f j i ≤ g i j + g j i := by
    unfold f g
    rw [pair_energy _ _ _ _ _ _ _ h]
    exact least _ _ _ (pair_min X u v W C i j h)
  have he (i j : Fin n) : f i j + f j i ≤ g i j + g j i := by
    rcases lt_trichotomy i j with h|h|h
    · exact hp i j h
    · subst j
      simp only [f,g,diagonal]
      nlinarith [sq_nonneg (residual X C u v W i i)]
    · rw [add_comm, add_comm (g i j)]
      exact hp j i h
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ he i j
  simp only [Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (f := fun i j ↦ f j i), Finset.sum_comm (f := fun i j ↦ g j i)] at hh
  change (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, g i j
  omega

def squared := ∑ i, ∑ j, split (pairError X D u v W i j)

theorem exact_energy :
    energy (residual X (balanced X D u v W) u v W) = squared X D u v W := by
  let f := fun i j ↦ (residual X (balanced X D u v W) u v W i j)^2
  let g := fun i j ↦ split (pairError X D u v W i j)
  have hp (i j : Fin n) (h : i < j) : f i j + f j i = g i j + g j i := by
    have hz : g j i = 0 := by simp [g,pairError,not_lt.mpr h.le,split]
    rw [hz,add_zero]
    exact pair_energy X D u v W i j h
  have he (i j : Fin n) : f i j + f j i = g i j + g j i := by
    rcases lt_trichotomy i j with h|h|h
    · exact hp i j h
    · subst j
      simp [f,g,diagonal,pairError,split]
    · rw [add_comm, add_comm (g i j)]
      exact hp j i h
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ he i j
  simp only [Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (f := fun i j ↦ f j i), Finset.sum_comm (f := fun i j ↦ g j i)] at hh
  change (∑ i, ∑ j, f i j) = ∑ i, ∑ j, g i j
  omega

def fixedCost (q E : ℕ) :=
  4 * (q * ((∑ t, charge n E (D.digits t)) + ∑ i, ∑ a, (D.B i a).natAbs * E)) +
    4 * (q + n*q)

def room (q E T : ℕ) := 4*q*T - fixedCost D q E

def fits (E T : ℕ) : Prop :=
  fixedCost D q E ≤ 4*q*T ∧ 18 * n * squared X D u v W ≤ (room D q E T : ℤ)^2

def check (C : Witness n r) (B E T : ℕ) : Prop :=
  safe (residual X C u v W) B ∧
    4 * (q * ((∑ t, charge n E (C.quad.digits t)) + Mixed.cost C E)) +
      B + 4 * (q + n*q) ≤ 4*q*T

theorem complete (E T : ℕ) (h : fits X D u v W E T) :
    check X u v W (balanced X D u v W) (room D q E T) E T := by
  refine ⟨⟨diagonal _ _ _ _ _,?_⟩,?_⟩
  · rw [exact_energy]
    exact h.2
  · have ha := h.1
    unfold room
    simp only [fixedCost,balanced,finish,Mixed.cost] at ha ⊢
    omega

theorem necessary (C : Witness n r) (B E T : ℕ) (h : check X u v W C B E T) :
    fits X (forget C) u v W E T := by
  have ht : fixedCost (forget C) q E + B ≤ 4*q*T := by
    have hh := h.2
    simp only [fixedCost,forget,Mixed.cost] at hh ⊢
    omega
  refine ⟨by omega,?_⟩
  rw [← exact_energy]
  have hb : B ≤ room (forget C) q E T := by unfold room; omega
  exact (mul_le_mul_of_nonneg_left (minimal_energy X u v W C) (by positivity)).trans
    (h.1.2.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) 2))

theorem check_iff (E T : ℕ) :
    check X u v W (balanced X D u v W) (room D q E T) E T ↔ fits X D u v W E T := by
  constructor
  · intro h
    exact necessary X u v W (balanced X D u v W) _ E T h
  · exact complete X D u v W E T

theorem optimal (E T : ℕ) :
    fits X D u v W E T ↔ ∃ C B, forget C = D ∧ check X u v W C B E T := by
  constructor
  · exact fun h ↦ ⟨_,_,rfl,complete X D u v W E T h⟩
  · rintro ⟨C,B,rfl,h⟩
    exact necessary X u v W C B E T h

theorem triangular (E T : ℕ) (h : fits X D u v W E T) :
    fits X (upper D) u v W E T := by
  have ht : fixedCost (upper D) q E ≤ fixedCost D q E := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (charge_upper D E) _))) _
  have hb : room D q E T ≤ room (upper D) q E T := Nat.sub_le_sub_left ht _
  refine ⟨ht.trans h.1,?_⟩
  simp only [squared,error_upper]
  exact h.2.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) 2)

theorem finite_iff {E T : ℕ} (he : 0 < E) (hq : 2*T < q) :
    (∃ C B, check X u v W C B E T) ↔
    ∃ p : Packed q n r, fits X (unpack p) u v W E T := by
  constructor
  · rintro ⟨C,B,h⟩
    let U := upper (forget C)
    have hu : fits X U u v W E T :=
      triangular _ _ _ _ _ E T (necessary X u v W C B E T h)
    have hc : (∑ t, charge n E (U.digits t)) + (∑ i, ∑ a, (U.B i a).natAbs * E) ≤ T := by
      have ht := hu.1
      unfold fixedCost at ht
      rw [Nat.mul_assoc 4 q T] at ht
      exact Nat.le_of_mul_le_mul_left (by omega) (NeZero.pos q)
    refine ⟨pack q U, ?_⟩
    rw [unpack_pack_of_cost U (triangular_upper _) he hq hc]
    exact hu
  · rintro ⟨p,h⟩
    exact ⟨_,_,complete X _ u v W E T h⟩

theorem split_eq (z : ℤ) : split z = (z^2 + 1) / 2 := by
  have h : z - 2*(z/2) = 0 ∨ z - 2*(z/2) = 1 := by omega
  have hh : 2*split z = z^2 + (z - 2*(z/2))^2 := by unfold split; ring
  rcases h with h|h <;> rw [h] at hh <;> norm_num at hh <;> omega

open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {m : ℕ → ℕ}
abbrev Proposal (k a : ℕ) := Fraction.Masks k a → Packed (modulus k) (dimension k) a
variable (H : ∀ k, Proposal k (m k))

def build (k : ℕ) : Search k (m k) := fun A ↦
  let U := unpack (H k A)
  (balanced (A,0) U (first k) (second k) (2^levelAt k),
    room U (modulus k) (narrowPrecision k) (precision k))

def accepts (k : ℕ) (A : Fraction.Masks k (m k)) :=
  fits (A,0) (unpack (H k A)) (first k) (second k) (2^levelAt k)
    (narrowPrecision k) (precision k)

theorem passes_iff (k : ℕ) (A : Fraction.Masks k (m k)) :
    passesAt (r := m) (build H) k A ↔ accepts H k A := by
  let U := unpack (H k A)
  change check (A,0) (first k) (second k) (2^levelAt k)
    (balanced (A,0) U (first k) (second k) (2^levelAt k))
    (room U (modulus k) (narrowPrecision k) (precision k))
    (narrowPrecision k) (precision k) ↔ _
  exact check_iff (A,0) U (first k) (second k) (2^levelAt k) (narrowPrecision k) (precision k)

theorem circular (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) *
      Pr[accepts H k | $ᵗ Fraction.Masks k (m k)].toReal)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun a ↦ trials P a * m a)
        (solver (r := m) (build H) P)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Moment.circular (r := m) (build H) P D ?_ hz hc
  filter_upwards [hp] with k hk
  have he : passesAt (r := m) (build H) k = accepts H k :=
    funext fun A ↦ propext (passes_iff H k A)
  rwa [rateAt, he]

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Balance
