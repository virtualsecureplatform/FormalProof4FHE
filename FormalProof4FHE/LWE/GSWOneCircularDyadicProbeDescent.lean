import FormalProof4FHE.LWE.GSWOneCircularDiscPackingEstimate

/-! # Recovering a sign-changing layer using dyadic roots -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DyadicProbe
open scoped ComplexConjugate

/-! ## Unit phases for probes of dyadic order -/

section
variable {r : ℕ} {ω : ℂ}

def Root (r : ℕ) (ω : ℂ) := ω^(2^r) = -1

noncomputable def phase (r : ℕ) (ω : ℂ) (x : Fin (2^(r+1))) := ω^x.val

theorem Root.period (h : Root r ω) : ω^(2^(r+1)) = 1 := by
  rw [pow_succ,pow_mul,show ω^(2^r) = -1 from h]
  norm_num

theorem Root.unit (h : Root r ω) : ‖ω‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity : 2^(r+1) ≠ (0:ℕ))).mp
  rw [← norm_pow,h.period,norm_one]

theorem Root.order (h : Root r ω) : orderOf ω = 2^(r+1) := by
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h.period)
  by_cases hh : j = r+1
  · rw [he,hh]
  obtain ⟨t,ht⟩ := Nat.pow_dvd_pow 2 (show j ≤ r by omega)
  have h₁ : ω^(2^r) = 1 := by rw [ht,← he,pow_mul,pow_orderOf_eq_one,one_pow]
  have h₂ : ω^(2^r) = -1 := h
  rw [h₁] at h₂
  norm_num at h₂

theorem Root.injective (h : Root r ω) : Function.Injective (phase r ω) := by
  intro x y he
  have hi (z : Fin (2^(r+1))) : z.val ∈ Set.Iio (orderOf ω) := by
    rw [Set.mem_Iio,h.order]
    exact z.isLt
  exact Fin.ext (pow_injOn_Iio_orderOf (hi x) (hi y) he)

theorem Root.norm (h : Root r ω) (x) : ‖phase r ω x‖ = 1 := by
  rw [phase,norm_pow,h.unit,one_pow]

theorem Root.cancel (h : Root r ω) (x) : phase r ω x * phase r ω (-x) = 1 := by
  rw [phase,phase,← pow_add,Fin.val_neg]
  split
  · rename_i hh
    simp [hh]
  rw [Nat.add_sub_of_le x.isLt.le,h.period]

def Separated (r : ℕ) (θ : ℝ) :=
  0 ≤ θ ∧ θ < 1 ∧ ∀ ω, Root r ω → DiscClip.Arc (phase r ω) θ

theorem separation (r : ℕ) : ∃ θ, Separated r θ := by
  let S := Polynomial.nthRootsFinset (2^r) (-1:ℂ)
  have hs (z : S) : Root r z := (Polynomial.mem_nthRootsFinset (by positivity) _).mp z.2
  obtain ⟨θ,h₀,h₁,hθ⟩ := DiscClip.available (fun z : S ↦ phase r z)
    (fun z ↦ (hs z).norm) (fun z ↦ (hs z).injective)
  refine ⟨θ,h₀,h₁,fun z hz ↦ ?_⟩
  exact hθ ⟨z,(Polynomial.mem_nthRootsFinset (by positivity) _).mpr hz⟩

theorem Root.halves (h : Root r ω) :
    ∃ ζ : ℂ, ζ^2 = ω ∧ Root (r+1) ζ ∧ Root (r+1) (-ζ) := by
  have h₀ : ∃ ζ : ℂ, ζ^2 = ω := by
    by_cases he : 1+ω = 0
    · exact ⟨Complex.I,Complex.I_sq.trans (by linear_combination -he)⟩
    let z := 1+ω
    have hz : z ≠ 0 := he
    have hh : ω * conj z = z := by
      unfold z
      rw [map_add,map_one,mul_add,mul_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        h.unit,one_pow,Complex.ofReal_one,add_comm]
    refine ⟨z/(‖z‖:ℂ),?_⟩
    have hp : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz).ne'
    rw [div_pow,div_eq_iff (pow_ne_zero 2 hp),← Complex.ofReal_pow,
      ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_left_comm,hh,pow_two]
  obtain ⟨ζ,hζ⟩ := h₀
  refine ⟨ζ,hζ,?_,?_⟩
  · rw [Root,pow_succ',pow_mul,hζ]
    exact h
  rw [Root,pow_succ',pow_mul,neg_sq,hζ]
  exact h

end

/-! ## Recovering a sign-changing layer using finer phases -/

section
variable {S X R : Type} [Fintype S] [Fintype X] [Nonempty X] [CommRing R]
local notation "Scores" => S → R → ℂ

def Eigen (F : Scores) (ω : ℂ) (b : R) := ∀ u y, ω * F u (y-b) = F u y

def Tested (F : Scores) (m : S → X → ℕ) (r : ℕ) (b : R) (δ : ℝ) :=
  ∀ ω, Root r ω → ∀ y : R, ‖𝔼 u, 𝔼 x, ω^(m u x) * F u (y - b*(m u x:R))‖ ≤ δ

noncomputable def half (F : Scores) (ζ : ℂ) (b : R) : Scores :=
  fun u y ↦ F u y + ζ * F u (y-b)

variable {F : S → R → ℂ} {ω ζ : ℂ} {m : S → X → ℕ} {b c : R} {r : ℕ} {δ : ℝ}

omit [Fintype S] in
theorem split (he : Eigen F ω (b*2)) (hz : ζ^2 = ω) :
    Eigen (half F ζ b) ζ b := by
  intro u y
  simp only [half,mul_add,← mul_assoc,← sq,hz,sub_sub,← mul_two]
  rw [he u y,add_comm]

omit [Fintype S] in
theorem powers (he : Eigen F ω b) (u : S) (y : R) (i : ℕ) :
    ω^i * F u (y-b*(i:R)) = F u y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub,pow_succ,mul_assoc,he,ih]

omit [Nonempty X] in
theorem shifted (ht : Tested F m r b δ) (hz : ‖ζ‖ = 1) :
    Tested (half F ζ c) m r b (δ+δ) := by
  intro w hw y
  have he (u : S) (x : X) :
      w^(m u x) * half F ζ c u (y-b*(m u x:R)) =
        w^(m u x) * F u (y-b*(m u x:R)) + ζ * (w^(m u x) * F u (y-c-b*(m u x:R))) := by
    rw [half,mul_add,sub_right_comm,mul_left_comm]
  simp only [he,Finset.expect_add_distrib,← Finset.mul_expect]
  refine (norm_add_le _ _).trans (add_le_add (ht w hw y) ?_)
  rw [norm_mul,hz,one_mul]
  exact ht w hw (y-c)

theorem descend (a : ℕ) (hω : Root r ω) (he : Eigen F ω (b*2^a))
    (ht : Tested F m (r+a) b δ) (y : R) : ‖𝔼 u, F u y‖ ≤ 2^a*δ := by
  induction a generalizing F ω r δ with
  | zero =>
    rw [pow_zero,mul_one] at he
    have hp := ht ω hω y
    simp only [powers he,Finset.expect_const Finset.univ_nonempty] at hp
    simpa using hp
  | succ a ih =>
    obtain ⟨z,hz,h₁,h₂⟩ := hω.halves
    rw [pow_succ,← mul_assoc] at he
    rw [show r+(a+1) = r+1+a by omega] at ht
    have hu := ih h₁ (split he hz) (shifted ht h₁.unit)
    have hv := ih h₂ (split he (show (-z)^2 = ω by rw [neg_sq,hz])) (shifted ht h₂.unit)
    have hb := (norm_add_le _ _).trans (add_le_add hu hv)
    rw [← Finset.expect_add_distrib] at hb
    have ha (u) : half F z (b*2^a) u y + half F (-z) (b*2^a) u y = 2*F u y := by
      unfold half
      ring
    simp only [ha,← Finset.mul_expect,norm_mul,Complex.norm_ofNat] at hb
    rw [pow_succ]
    linarith only [hb]

theorem extract (h : ∀ u y, F u (y + b*2^r) = -F u y)
    (ht : Tested F m r b δ) (y : R) : ‖𝔼 u, F u y‖ ≤ 2^r*δ := by
  have he : Eigen F (-1) (b*2^r) := by
    intro u z
    simpa using (h u (z-b*2^r)).symm
  exact descend r (by simp [Root] : Root 0 (-1)) he (by simpa using ht) y

end

end FormalProof4FHE.LWE.GSWOneCircular.DyadicProbe
