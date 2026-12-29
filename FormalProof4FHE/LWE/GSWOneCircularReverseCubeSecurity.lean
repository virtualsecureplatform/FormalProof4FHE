import FormalProof4FHE.LWE.GSWOneCircularReverseCubeRate

/-! # The uniform cost of deciding a stored test -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ReverseCube
open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal
open RareShift (diff step)

/-! ## A comparison driven by the cost on uniform inputs -/

section
variable {X J : Type} [AddCommGroup X] [Fintype X] [Fintype J]
  (d : J → X) (R : ProbComp X)

variable [Nonempty X] [Nonempty J]
variable {A : ℕ → (X → ℝ) → Prop} {w : X → J → ℝ} {f : X → ℝ}
    {b D : ℕ} {q ε : ℝ}
variable (hc : Closed A w b) (ht : Terminal d R A w D ε)
    (h : Supported d w f) (hf : ∀ x y, |f x - f y| ≤ 1)
    (hb : 1 ≤ b) (hq : 0 ≤ q) (hq' : q ≤ 1) (he : 0 ≤ ε)
include hc ht h hf hb hq hq' he

omit [Nonempty X] in
theorem rate {n t : ℕ} (hm : 1 ≤ t) (hd : n+t ≤ D) :
    Rate d R A f t n ((2*D*q)^t) ((4*D*b)^t*(excess w q + ε)) := by
  induction t,hm using Nat.le_induction generalizing n with
  | base =>
    intro K hk z
    have hu := hc.2.1 n K hk
    refine (start d R hc ht h hf hd hk z).trans ?_
    exact (add_le_add (load_le w q hu) le_rfl).trans
      (first (by omega) hb hq he (excess_nonneg w q) (Finset.expect_nonneg fun y _ ↦ (hu y).1))
  | succ t hm ih =>
    intro K hk z
    have hu := hc.2.1 n K hk
    refine (extend d R hc h (ih (n := n+1) (by omega)) hk z).trans ?_
    have hs := mul_le_mul_of_nonneg_left (load_le w q hu)
      (show (0:ℝ) ≤ (2*D*q)^t by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by positivity)).trans
      (increase (by omega) hb hq hq' he (excess_nonneg w q)
        (Finset.expect_nonneg fun y _ ↦ (hu y).1))

theorem endpoint (hd : 1 ≤ D) (z : X) :
    norm d R D f (fun _ ↦ 1) z ≤ (2*D*q)^D + (4*D*b)^D*(excess w q + ε) := by
  simpa only [Finset.expect_const Finset.univ_nonempty,mul_one] using
    rate d R hc ht h hf hb hq hq' he hd (n := 0) (by omega) _ hc.1 z

end

section

variable {X J : Type} [AddCommGroup X] [Fintype X] [Fintype J] [Nonempty J]
  (d : J → X) (R : ProbComp X)

noncomputable def profile (f : X → ℝ) (c : ℝ) (z : X) :=
  expectation R (fun x ↦ f (x+z)) - c

theorem iterate (f : X → ℝ) (c : ℝ) (z : X) {t : ℕ} (ht : 1 ≤ t) :
    (diff d)^[t] (profile R f c) z =
      expectation R (fun x ↦ (diff d)^[t] f (x+z)) := by
  induction t,ht using Nat.le_induction generalizing z with
  | base =>
    simp only [Function.iterate_one,diff,Pi.sub_apply,step,profile,
      Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
      sub_sub_sub_cancel_right,add_assoc,SquaredBias.expectation_sub,interchange]
  | succ t _ ih =>
    simp only [Function.iterate_succ_apply',diff,Pi.sub_apply,step,ih,add_assoc,
      SquaredBias.expectation_sub,interchange]

theorem mixed (f : X → ℝ) (c : ℝ) (z : X) {t : ℕ} (ht : 1 ≤ t) :
    |(diff d)^[t] (profile R f c) z| ≤ norm d R t f (fun _ ↦ 1) z := by
  rw [iterate d R f c z ht,norm]
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (power d _ _ _) ENNReal.toReal_nonneg

theorem finite [Nonempty X] {A : ℕ → (X → ℝ) → Prop} {w : X → J → ℝ} {f : X → ℝ}
    {b D : ℕ} {q ε δ : ℝ} (hc : Closed A w b) (ht : Terminal d R A w D ε)
    (h : Supported d w f) (hf : ∀ x y, |f x - f y| ≤ 1)
    (hb : 1 ≤ b) (hd : 1 ≤ D) (hq : 0 ≤ q) (hq' : q ≤ 1) (he : 0 ≤ ε)
    (c : ℝ) (hs : ∀ z, |step d (profile R f c) z| ≤ δ) :
    |expectation R f - c| ≤
      (2^D-1)*δ + ((2*D*q)^D + (4*D*b)^D*(excess w q + ε)) := by
  have hb' : LocalChanges.Bound d D ((2*D*q)^D + (4*D*b)^D*(excess w q + ε))
      (profile R f c) :=
    fun z ↦ (mixed d R f c z hd).trans (endpoint d R hc ht h hf hb hq hq' he hd z)
  simpa only [profile,add_zero] using LocalChanges.estimate d hb' hs 0

end

/-! ## One label for each weight in the last increment -/

section
variable {X J : Type} [AddCommGroup X] [Fintype X] [Fintype J]
  (d : J → X) (R : ProbComp X)

variable {L : Type} {b D : ℕ}

/-- Each direction is assigned b labels, with possible repetitions. -/
noncomputable def weights (tag : J → Fin b → L) (v : L → X → ℝ) (y : X) (j : J) :=
  ∑ i, v (tag j i) y

def Extend (A : ℕ → (X → ℝ) → Prop) (v : L → X → ℝ) :=
  A 0 (fun _ ↦ 1) ∧
  (∀ n K, A n K → ∀ y, 0 ≤ K y ∧ K y ≤ 1) ∧
  ∀ n K, A n K → ∀ l z, A (n+1) (fun y ↦ K (y+z)*v l (y+z))

def Indexed (A : ℕ → (X → ℝ) → Prop) (L : Type) (D : ℕ) (δ : ℝ) :=
  ∀ n, n ≤ D → ∀ (H : L → X → ℝ), (∀ l, A n (H l)) → ∀ a : J → L, ∀ z,
    (𝔼 j, |expectation R (fun x ↦ H (a j) (x+z+d j)) - 𝔼 y, H (a j) y|) ≤ δ

variable {A : ℕ → (X → ℝ) → Prop} {v : L → X → ℝ} {δ : ℝ}

omit [Fintype X] [Fintype J] in
theorem closed (tag : J → Fin b → L) (ha : Extend A v) : Closed A (weights tag v) b := by
  refine ⟨ha.1,ha.2.1,fun n K hk j z ↦ ?_⟩
  exact ⟨fun i y ↦ K (y+z)*v (tag j i) (y+z),fun i ↦ ha.2.2 n K hk _ _,
    fun y ↦ Finset.mul_sum _ _ _⟩

theorem terminal (tag : J → Fin b → L) (ha : Extend A v)
    (hi : Indexed d R A L D δ) :
    Terminal d R A (weights tag v) D (b*δ) := by
  intro n hn K hk z
  have h (i : Fin b) (_ : i ∈ Finset.univ) :
      (𝔼 j, expectation R (fun x ↦ K (x+z+d j)*v (tag j i) (x+z+d j))) -
        (𝔼 j, 𝔼 y, K y*v (tag j i) y) ≤ δ := by
    have hh := hi (n+1) hn (fun l y ↦ K y*v l y)
      (fun l ↦ by simpa only [add_zero] using ha.2.2 n K hk l 0) (fun j ↦ tag j i) z
    rw [← Finset.expect_sub_distrib]
    exact (Finset.expect_le_expect (fun j _ ↦ le_abs_self _)).trans hh
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,sub_le_iff_le_add'] at hh
  have he (G : Fin b → X → ℝ) :
      expectation R (fun x ↦ ∑ i, G i x) = ∑ i, expectation R (G i) := by
    simp only [expectation,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [load,weights,Finset.mul_sum,he,Finset.expect_sum_comm]
  exact hh

theorem simple [Nonempty J] [Nonempty L] (hi : Indexed d R A L D δ) {f : X → ℝ}
    (hf : A 0 f) (z : X) : |step d (profile R f (𝔼 y, f y)) z| ≤ δ := by
  obtain ⟨l⟩ := ‹Nonempty L›
  refine (Finset.abs_expect_le _ _).trans ?_
  simpa only [profile,add_assoc] using hi 0 (Nat.zero_le _) (fun _ ↦ f)
    (fun _ ↦ hf) (fun _ ↦ l) z

theorem comparison [Nonempty X] [Nonempty J] [Nonempty L]
    (tag : J → Fin b → L) (ha : Extend A v) (hi : Indexed d R A L D δ)
    {f : X → ℝ} (hf : A 0 f) (h : Supported d (weights tag v) f)
    (hb : 1 ≤ b) (hd : 1 ≤ D) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (he : 0 ≤ δ) :
    |expectation R f - 𝔼 y, f y| ≤
      (2^D-1)*δ + ((2*D*q)^D + (4*D*b)^D*(excess (weights tag v) q + b*δ)) := by
  have hu := ha.2.1 0 f hf
  exact finite d R (closed tag ha) (terminal d R tag ha hi) h (fun x y ↦ abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (hu y).1).trans (hu x).2,(sub_le_self _ (hu x).1).trans (hu y).2⟩)
    hb hd hq hq' (by positivity) _ (simple d R hi hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.ReverseCube
