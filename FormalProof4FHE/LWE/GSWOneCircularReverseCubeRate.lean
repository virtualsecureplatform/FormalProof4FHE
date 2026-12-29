import FormalProof4FHE.LWE.GSWOneCircularReverseCubeCharge

/-! # Transferring one weight through the comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ReverseCube
open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

/-! ## Tests of the last increment and weights on uniform inputs -/

section
variable {X J : Type} [AddCommGroup X] [Fintype X] [Fintype J]
  (d : J → X) (R : ProbComp X)

/-- One further multiplication by a weight can be written using at
most b tests at the next level. -/
def Closed (A : ℕ → (X → ℝ) → Prop) (w : X → J → ℝ) (b : ℕ) :=
  A 0 (fun _ ↦ 1) ∧
  (∀ n K, A n K → ∀ y, 0 ≤ K y ∧ K y ≤ 1) ∧
  ∀ n K, A n K → ∀ j z, ∃ H : Fin b → X → ℝ, (∀ i, A (n+1) (H i)) ∧
    ∀ y, K (y+z) * w (y+z) j = ∑ i, H i y

noncomputable def excess (w : X → J → ℝ) (q : ℝ) :=
  𝔼 y, max ((𝔼 j, w y j) - q) 0

noncomputable def load (w : X → J → ℝ) (K : X → ℝ) :=
  𝔼 j, 𝔼 y, K y * w y j

def Terminal (A : ℕ → (X → ℝ) → Prop) (w : X → J → ℝ) (D : ℕ) (ε : ℝ) :=
  ∀ n, n < D → ∀ K, A n K → ∀ z,
    (𝔼 j, expectation R fun x ↦ K (x+z+d j) * w (x+z+d j) j) ≤ load w K + ε

noncomputable def norm (t : ℕ) (f K : X → ℝ) (z : X) :=
  expectation R (fun x ↦ mass d t f K (x+z))

omit [AddCommGroup X] in
theorem excess_nonneg (w : X → J → ℝ) (q : ℝ) : 0 ≤ excess w q :=
  Finset.expect_nonneg fun _ _ ↦ le_max_right _ _

omit [AddCommGroup X] in
theorem load_le (w : X → J → ℝ) (q : ℝ) {K : X → ℝ} (hk : ∀ y, 0 ≤ K y ∧ K y ≤ 1) :
    load w K ≤ q * (𝔼 y, K y) + excess w q := by
  rw [load,Finset.expect_comm,excess,Finset.mul_expect,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun y _ ↦ ?_
  rw [← Finset.mul_expect,mul_comm q,← sub_le_iff_le_add',← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ (0:ℝ)) (hk y).1).trans
    (mul_le_of_le_one_left (le_max_right _ _) (hk y).2)

theorem move (g : X → ℝ) (z : X) : (𝔼 y, g (y+z)) = 𝔼 y, g y :=
  Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ ↦ rfl)

omit [AddCommGroup X] in
theorem ordered {g h : X → ℝ} (hg : ∀ x, g x ≤ h x) :
    expectation R g ≤ expectation R h :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hg x) ENNReal.toReal_nonneg

omit [AddCommGroup X] in
theorem interchange (g : J → X → ℝ) :
    expectation R (fun x ↦ 𝔼 j, g j x) = 𝔼 j, expectation R (g j) := by
  unfold expectation
  simp only [Finset.mul_expect,Finset.expect_sum_comm]

theorem start {A : ℕ → (X → ℝ) → Prop} {w : X → J → ℝ} {D b : ℕ} {ε : ℝ}
    {f K : X → ℝ} {n : ℕ} (hc : Closed A w b) (ht : Terminal d R A w D ε)
    (h : Supported d w f) (hf : ∀ x y, |f x - f y| ≤ 1)
    (hn : n < D) (hk : A n K) (z : X) :
    norm d R 1 f K z ≤ load w K + ε := by
  refine (ordered R (fun x ↦ last d h (fun y ↦ (hc.2.1 _ _ hk y).1) hf (x+z))).trans ?_
  rw [interchange]
  exact ht n hn K hk z

theorem next {w : X → J → ℝ} {f K : X → ℝ} (h : Supported d w f)
    (hk : ∀ y, 0 ≤ K y) (t : ℕ) (z : X) :
    norm d R (t+1) f K z ≤ (t+1:ℝ) * 𝔼 i,
      (norm d R t f (fun y ↦ K y * w y i) (z+d i) +
       norm d R t f (fun y ↦ K (y+d i) * w (y+d i) i) z) := by
  refine (ordered R (fun x ↦ remove d h hk t (x+z))).trans_eq ?_
  simp only [add_assoc,expectation_const_mul,interchange,expectation_add,norm]

end

/-! ## Iterating the estimate without conditioning on the genuine input -/

section
variable {X J : Type} [AddCommGroup X] [Fintype X] [Fintype J]
  (d : J → X) (R : ProbComp X)

def Rate (A : ℕ → (X → ℝ) → Prop) (f : X → ℝ) (t n : ℕ) (a e : ℝ) :=
  ∀ K, A n K → ∀ z, norm d R t f K z ≤ a * (𝔼 y, K y) + e

theorem sum {b : ℕ} (t : ℕ) (f : X → ℝ) (H : Fin b → X → ℝ) (z : X) :
    norm d R t f (fun y ↦ ∑ i, H i y) z = ∑ i, norm d R t f (H i) z := by
  simp only [norm,expectation,split,Finset.mul_sum]
  rw [Finset.sum_comm]

variable {A : ℕ → (X → ℝ) → Prop} {w : X → J → ℝ} {f K : X → ℝ}
  {b t n : ℕ} {a e : ℝ}

theorem product (hc : Closed A w b) (hr : Rate d R A f t (n+1) a e) (hk : A n K)
    (i : J) (u z : X) :
    norm d R t f (fun y ↦ K (y+u)*w (y+u) i) z ≤ a * (𝔼 y, K y * w y i) + b*e := by
  obtain ⟨H,hh,he⟩ := hc.2.2 _ _ hk i u
  rw [← move (fun y ↦ K y * w y i) u]
  simp_rw [he]
  rw [sum,Finset.expect_sum_comm,Finset.mul_sum]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum
      (s := Finset.univ) (fun i _ ↦ hr _ (hh i) z)

theorem extend [Nonempty J] (hc : Closed A w b) (h : Supported d w f)
    (hr : Rate d R A f t (n+1) a e) (hk : A n K) (z : X) :
    norm d R (t+1) f K z ≤ 2*(t+1:ℝ) * (a * load w K + b*e) := by
  refine (next d R h (fun y ↦ (hc.2.1 _ _ hk y).1) t z).trans ?_
  have h₁ (i : J) : norm d R t f (fun y ↦ K y * w y i) (z+d i) ≤
      a * (𝔼 y, K y * w y i) + b*e := by
    simpa only [add_zero] using product d R hc hr hk i 0 (z+d i)
  have h₂ := Finset.expect_le_expect (s := Finset.univ) fun i _ ↦
    add_le_add (h₁ i) (product d R hc hr hk i (d i) z)
  refine (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (t+1:ℝ) by positivity)).trans_eq ?_
  simp only [load,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty]
  ring

end

section

variable {D t b : ℕ} {q ε g u : ℝ}

theorem first (hd : 1 ≤ D) (hb : 1 ≤ b) (hq : 0 ≤ q) (he : 0 ≤ ε)
    (hg : 0 ≤ g) (hu : 0 ≤ u) :
    q*u + g + ε ≤ (2*D*q)^1*u + (4*D*b)^1*(g+ε) := by
  have hx : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hy : (1:ℝ) ≤ b := by exact_mod_cast hb
  rw [pow_one,pow_one,add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hu)
    (le_mul_of_one_le_left (by positivity) ?_)
  · exact le_mul_of_one_le_left hq (by linarith)
  exact one_le_mul_of_one_le_of_one_le (by linarith) hy

theorem increase (ht : t+1 ≤ D) (hb : 1 ≤ b) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (he : 0 ≤ ε) (hg : 0 ≤ g) (hu : 0 ≤ u) :
    2*(t+1:ℝ) * ((2*D*q)^t*(q*u + g) + b*((4*D*b)^t*(g+ε))) ≤
      (2*D*q)^(t+1)*u + (4*D*b)^(t+1)*(g+ε) := by
  have hy : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hw : (t:ℝ)+1 ≤ D := by exact_mod_cast ht
  have hl : (2*D*q)^t ≤ (b:ℝ)*(4*D*b)^t := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (le_mul_of_one_le_left (by positivity) hy)
    exact (mul_le_of_le_one_right (by positivity) hq').trans
      ((show (2:ℝ)*D ≤ 4*D by linarith [Nat.cast_nonneg (α := ℝ) D]).trans
        (le_mul_of_one_le_right (by positivity) hy))
  have h := mul_le_mul hl (le_add_of_nonneg_right he : g ≤ g+ε) hg (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))
    (by positivity)).trans ?_
  rw [mul_add (_^t)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h) le_rfl)
    (show (0:ℝ) ≤ 2*D by positivity)).trans_eq ?_
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.ReverseCube
