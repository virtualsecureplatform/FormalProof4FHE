import FormalProof4FHE.LWE.GSWOneCircularStoredParityHighDigits

/-! # One deterministic high-digit increment on one quadratic control body -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Step
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)
open scoped Classical

variable (k : ℕ) (f : Guess k)
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Y" => Body k

def unitAt (j : ℕ) : R := ((2 * wideRadius k : ℕ) : R) * 2^j

def Allowed (v : Y) : Prop :=
  v = 0 ∨ ∃ i : Fin M, active k i = true ∧ ∃ j < k, v = Pi.single i (unitAt k j)

theorem vanishes (hk : 1 ≤ k) : unitAt k k = 0 := by
  have h : 2 * wideRadius k * 2^k = modulus k := by
    rw [← radius_eq k hk,scale,pow_succ]
    ring
  unfold unitAt
  have he := congrArg (fun n : ℕ ↦ (n : R)) h
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_self] using he

variable {ε : ℝ}

def Bounded (e : ℝ) :=
  ∀ b v : Y, Allowed k v → payoff k f b - payoff k f (b+v) ≤ e

theorem column (hk : 1 ≤ k) (h : Bounded k f ε) (i : Fin M) (hi : active k i = true)
    (l j : ℕ) (hj : j+l = k) (n : ℕ) (b : Y) :
    payoff k f b ≤ payoff k f (b + Pi.single i (unitAt k j * n)) + l * ε := by
  induction l generalizing j n b with
  | zero =>
    simp only [add_zero] at hj
    rw [hj,vanishes k hk]
    simp
  | succ l ih =>
    let u := unitAt k j
    let v : Y := Pi.single i (u * ((n%2 : ℕ) : R))
    have hv : Allowed k v := by
      rcases Nat.mod_two_eq_zero_or_one n with hn|hn
      · left; simp [v,hn]
      · right
        exact ⟨i,hi,j,by omega,by simp [v,hn,u]⟩
    have he : (b+v) + Pi.single i (unitAt k (j+1) * (↑(n/2 : ℕ) : R)) =
        b + Pi.single i (unitAt k j * n) := by
      have ha : u * ((n%2 : ℕ) : R) + unitAt k (j+1) * (↑(n/2 : ℕ) : R) = unitAt k j * n := by
        have ht := congrArg (fun m : ℕ ↦ (m : R)) (Nat.mod_add_div n 2)
        simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ht
        unfold u unitAt
        rw [pow_succ]
        linear_combination ((2 * wideRadius k : ℕ) : R) * 2^j * ht
      rw [add_assoc]
      unfold v
      rw [← Pi.single_add,ha]
    have hu := ih (j+1) (by omega) (n/2) (b+v)
    rw [he] at hu
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith [h b v hv]

theorem across (hk : 1 ≤ k) (h : Bounded k f ε) (y : Y) (b : Y) :
    payoff k f b ≤ payoff k f (b + shift k (active k) y) + ↑(M*k) * ε := by
  have hn : 0 ≤ ε := by simpa using h 0 0 (.inl rfl)
  let z := shift k (active k) y
  have hs (i : Fin M) (x : Y) :
      payoff k f x ≤ payoff k f (x + Pi.single i (z i)) + k * ε := by
    cases he : active k i with
    | true =>
      simpa [z,shift,Lossy.Interval.mask,he,unitAt] using
        column k f hk h i he k 0 (by omega) (y i).val x
    | false =>
      simp [z,shift,Lossy.Interval.mask,he]
      positivity
  have ht (t : Finset (Fin M)) :
      payoff k f b ≤ payoff k f (b + ∑ i ∈ t, Pi.single i (z i)) + t.card * (k * ε) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,add_comm (Pi.single _ _),← add_assoc,Finset.card_insert_of_notMem hi,
        Nat.cast_succ,add_mul,one_mul]
      linarith [hs i (b + ∑ j ∈ t, Pi.single j (z j))]
  have hv : ∑ i : Fin M, Pi.single i (z i) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h' := ht Finset.univ
  rw [hv,Finset.card_univ,Fintype.card_fin,← mul_assoc] at h'
  simpa only [Nat.cast_mul] using h'

noncomputable def drop (v : Y) := wins k f - payoff k f v

theorem worst :
    ∃ b v : Y, Allowed k v ∧ Bounded k f (drop k (shifted k f (0,b)) v) := by
  let T := Y × {v : Y // Allowed k v}
  have hn : (Finset.univ : Finset T).Nonempty :=
    ⟨(0,⟨0,.inl rfl⟩),Finset.mem_univ _⟩
  obtain ⟨⟨b,v,hv⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun t : T ↦ payoff k f t.1 - payoff k f (t.1 + t.2.val)) hn
  refine ⟨b,v,hv,?_⟩
  rw [drop,← origin,translate_payoff,translate_payoff,add_zero]
  intro x u hu
  exact hm (x,⟨u,hu⟩) (Finset.mem_univ _)

theorem finite (hk : 1 ≤ k) (h : Bounded k f ε) :
    wins k f ≤ rate k f (active k) (cross k) + ↑(M*k) * ε := by
  obtain ⟨y,hy⟩ := reduced k f
  have ht := across k f hk h y 0
  rw [origin,zero_add] at ht
  exact ht.trans (add_le_add hy le_rfl)

/-- The challenge perturbation is fixed before the sample and can affect
only one quadratic control body. The zero choice covers empty index sets. -/
def Stable : Prop :=
  ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j) (v : ∀ j, Body j),
    (∀ j l, Builds (wires j) {fun x ↦ F j x l} (P.eval j)) →
    (∀ j, Allowed j (v j)) →
    negligible (fun j ↦ ENNReal.ofReal (drop j (F j) (v j)))

theorem circular_iff (hl : Hard dimension) : Circular ↔ Stable := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro hw P F v hf _
    refine negligible_of_le ?_ (hw P F hf)
    intro j
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (positive j (F j) (v j)))
  intro hs P F hf
  choose b v hv hb using fun j ↦ worst j (F j)
  let G := fun j ↦ shifted j (F j) (0,b j)
  have hg : ∀ j l, Builds (wires j) {fun x ↦ G j x l} ((queryPoly P).eval j) := by
    intro j l
    rw [query_eval]
    exact (translate (native j) (publicSamples j) (show modulus j = 2^width j by
      unfold modulus; rfl) (fun x ↦ F j x l) (hf j l) (0,b j)).budget (Nat.le_succ _)
  have hd := hs (queryPoly P) G v hg hv
  have hm : negligible (fun j ↦ ENNReal.ofReal
      (↑(count j * j) * drop j (G j) (v j))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hd (rowPolynomial * Polynomial.X))
    intro j
    rw [Polynomial.eval_mul,rowPolynomial_eval,Polynomial.eval_X,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (endpoint F hl hf) hm)
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact ENNReal.ofReal_le_ofReal (finite j (F j) hj (hb j))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Step
