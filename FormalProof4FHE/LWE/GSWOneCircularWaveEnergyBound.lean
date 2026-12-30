import FormalProof4FHE.LWE.GSWOneCircularMaskWaveSymmetry

/-! # Bounding mask correlations by smaller tests on one subcube -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WaveEnergy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction
open Finset
open MaskWave

section

variable {q n m w : ℕ} [NeZero q]
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Rows" => Finset (Fin n)
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Shift" => Bits n → (Fin m → ZMod q)

/-! ## Replacing the cross terms by uniform inputs -/

/-- Average over binary secrets, with the absolute value *inside*. -/
noncomputable def deviation (z : Shift) (F : Fn) : ℝ :=
  𝔼 s, |(𝔼 A, F (emit z s A)) - 𝔼 X, F X|

def Bounded (F : Fn) : Prop := ∀ X, |F X| ≤ 1

theorem square_mean {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  let c := 𝔼 i, f i
  have h : (0:ℝ) ≤ 𝔼 i, (f i ^ 2 - 2*c*f i + c^2) :=
    expect_nonneg fun i _ ↦ by nlinarith [sq_nonneg (f i - c)]
  rw [expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const univ_nonempty] at h
  dsimp only [c] at h
  nlinarith

theorem mean_product (z : Shift) (U V : Rows) (G : Fn) (hg : Bounded G) :
    (𝔼 s, 𝔼 A, wave s U * wave s V * G (emit z s A)) ≤
      deviation z G + if U = V then 1 else 0 := by
  let c := 𝔼 X, G X
  have h (s : K) : (𝔼 A, wave s U * wave s V * G (emit z s A)) ≤
      |(𝔼 A, G (emit z s A)) - c| + wave s U * wave s V * c := by
    rw [← mul_expect,← sub_le_iff_le_add,← mul_sub]
    exact (le_abs_self _).trans_eq (by rw [abs_mul,abs_mul,abs_wave,abs_wave,one_mul,one_mul])
  refine (expect_le_expect (fun s _ ↦ h s)).trans ?_
  rw [expect_add_distrib,← expect_mul,orthogonal]
  refine add_le_add le_rfl ?_
  by_cases he : U = V
  · rw [ite_eq_left he,one_mul]
    exact expect_le univ_nonempty fun X _ ↦ (le_abs_self _).trans (hg X)
  simp [he]

noncomputable def cross (j : Pos) (t : ℕ) (F : Fn) (U V : Rows) (X : Raw) : ℝ :=
  F (act j t U X) * F (act j t V X)

omit [NeZero q] in
theorem Bounded.cross_bound {F : Fn} (hf : Bounded F) (j : Pos) (t : ℕ) (U V : Rows) :
    Bounded (cross j t F U V) := by
  intro X
  rw [cross,abs_mul]
  exact (mul_le_mul (hf _) (hf _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

omit [NeZero q] in
theorem corr_square (T : Rows) (j : Pos) (t : ℕ) (s : K) (F : Fn) (X : Raw) :
    |corr T j t s F X| ^ 2 =
      𝔼 U ∈ T.powerset, 𝔼 V ∈ T.powerset, wave s U * wave s V * cross j t F U V X := by
  rw [sq_abs,sq,corr,expect_mul]
  refine expect_congr rfl fun U _ ↦ ?_
  rw [mul_expect]
  refine expect_congr rfl fun V _ ↦ ?_
  unfold cross
  ring

/-! ## A diagonal estimate for the averaged absolute coefficient -/

theorem diagonal (T U : Rows) (hu : U ∈ T.powerset) :
    (𝔼 V ∈ T.powerset, if U = V then (1:ℝ) else 0) = (1/2:ℝ)^T.card := by
  rw [Finset.expect_eq_sum_div_card,Finset.sum_ite_eq,ite_eq_left hu,card_powerset]
  simp

/-- A probe on d mask bits pays the diagonal 2⁻ᵈ plus the error
for products of two translates of a single test, under a square root. -/
theorem energy {z : Shift} {T : Rows} {j : Pos} {t : ℕ} {F : Fn}
    (hf : Bounded F) {ε : ℝ}
    (h : ∀ U ∈ T.powerset, ∀ V ∈ T.powerset, deviation z (cross j t F U V) ≤ ε) :
    mass z T j t F ≤ Real.sqrt (ε + (1/2:ℝ)^T.card) := by
  apply Real.le_sqrt_of_sq_le
  refine (square_mean _).trans ((expect_le_expect (fun s _ ↦ square_mean _)).trans ?_)
  simp only [corr_square,expect_comm univ T.powerset]
  refine expect_le (powerset_nonempty T) fun U hu ↦ ?_
  rw [← diagonal T U hu,← expect_const (powerset_nonempty T) ε,← expect_add_distrib]
  refine expect_le_expect fun V hv ↦ ?_
  exact (mean_product z U V _ (hf.cross_bound j t U V)).trans
    (add_le_add (h U hu V hv) le_rfl)

theorem energy_le {z : Shift} {T : Rows} {j : Pos} {t d : ℕ} {F : Fn}
    (hf : Bounded F) (hd : d ≤ T.card) {ε : ℝ}
    (h : ∀ U ∈ T.powerset, ∀ V ∈ T.powerset, deviation z (cross j t F U V) ≤ ε) :
    mass z T j t F ≤ Real.sqrt (ε + (1/2:ℝ)^d) :=
  (energy hf h).trans <| Real.sqrt_le_sqrt <| add_le_add le_rfl
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd)

/-! ## Selecting among local tests -/

/-- At each input, one member of the finite family agrees throughout
the entire selected subcube. The member may depend on the input. -/
def Covers (T : Rows) (j : Pos) (t : ℕ) (P : Finset (Fn)) (F : Fn) : Prop :=
  ∀ X, ∃ G ∈ P, ∀ U ∈ T.powerset, F (act j t U X) = G (act j t U X)

theorem expect_sum {ι κ : Type} [Fintype ι] (S : Finset κ) (f : ι → κ → ℝ) :
    (𝔼 i, ∑ x ∈ S, f i x) = ∑ x ∈ S, 𝔼 i, f i x := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [sum_comm,sum_div]

theorem Covers.mass_le {T : Rows} {j : Pos} {t : ℕ} {F : Fn} {P : Finset (Fn)}
    (hp : Covers T j t P F) (z : Shift) :
    mass z T j t F ≤ ∑ G ∈ P, mass z T j t G := by
  unfold mass
  simp only [← expect_sum]
  refine expect_le_expect fun s _ ↦ expect_le_expect fun A _ ↦ ?_
  obtain ⟨G,hG,he⟩ := hp (emit z s A)
  have hh : corr T j t s F (emit z s A) = corr T j t s G (emit z s A) :=
    expect_congr rfl fun U hU ↦ by rw [he U hU]
  rw [hh]
  exact single_le_sum (f := fun H ↦ |corr T j t s H (emit z s A)|)
    (fun _ _ ↦ abs_nonneg _) hG

theorem Covers.estimate {T : Rows} {j : Pos} {t : ℕ} {F : Fn} {P : Finset (Fn)}
    (hp : Covers T j t P F) {z : Shift} {d r : ℕ} {ε : ℝ}
    (hd : d ≤ T.card) (hr : P.card ≤ r) (hb : ∀ G ∈ P, Bounded G)
    (h : ∀ G ∈ P, ∀ U ∈ T.powerset, ∀ V ∈ T.powerset, deviation z (cross j t G U V) ≤ ε) :
    mass z T j t F ≤ r * Real.sqrt (ε + (1/2:ℝ)^d) := by
  refine (hp.mass_le z).trans ?_
  have hm := sum_le_card_nsmul P (mass z T j t) (Real.sqrt (ε + (1/2:ℝ)^d))
    (fun G hG ↦ energy_le (hb G hG) hd (h G hG))
  rw [nsmul_eq_mul] at hm
  exact hm.trans <| mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (Real.sqrt_nonneg _)

theorem insensitive {T : Rows} {j : Pos} {t : ℕ} {F : Fn} (hf : Bounded F)
    (h : ∀ X, ∀ U ∈ T.powerset, F (act j t U X) = F X)
    (z : Shift) {d : ℕ} (hd : d ≤ T.card) :
    mass z T j t F ≤ Real.sqrt ((1/2:ℝ)^d) := by
  let I : Fn := fun _ ↦ 1
  have hi : mass z T j t F ≤ mass z T j t I := by
    refine expect_le_expect fun s _ ↦ expect_le_expect fun A _ ↦ ?_
    let X := emit z s A
    have hh : corr T j t s F X = corr T j t s I X * F X := by
      rw [corr,corr,expect_mul]
      refine expect_congr rfl fun U hu ↦ ?_
      rw [h X U hu]
      simp [I]
    dsimp only [X] at hh
    rw [hh,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf _)
  refine hi.trans ?_
  have he := energy_le (j := j) (t := t) (z := z) (F := I) (by simp [I,Bounded]) hd
    (ε := 0) (by simp [deviation,cross,I])
  rwa [zero_add] at he

end

end FormalProof4FHE.LWE.GSWOneCircular.WaveEnergy
