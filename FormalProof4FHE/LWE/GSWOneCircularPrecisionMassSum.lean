import FormalProof4FHE.LWE.GSWOneCircularPrecisionMassWeighted

/-! # A response estimate for signed sums of tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionMass
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativePublic (run bump)
open NativeHalf (after applyStep)
open NativeBias (uniform_average iid_average)

open MaskPrecision (OddShift smooth smooth_add smooth_bound changeRows phase erase Free)
open NativeParity (accept)
open Extrapolate (score)

/-! ## The signed response change for an individual summand -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "hiBit" => ((q / 2 : ℕ) : ZMod q)

local notation "Term" => BatchTranscript (ZMod q) n m → ℝ

def contrast (j : Pos) (s : K) (v : Body) (g : Term) (A : Mask) (z : Q) :=
  sample j s v g A z - sample j s v g A (z+hiBit)

theorem contrast_bound (j : Pos) (s : K) (v : Body) (g : Term) (A : Mask) (z : Q) :
    |contrast j s v g A z| ≤ 2*mass j s v g A := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (le_mass _ _ _ _ _ _) (le_mass _ _ _ _ _ _))

omit [NeZero q] in
theorem contrast_top (he : q = 2*(q/2)) (j : Pos) (s : K) (v : Body) (g : Term)
    (A : Mask) (z : Q) : contrast j s v g A (z+hiBit) = -contrast j s v g A z := by
  have hz : hiBit + hiBit = 0 := by rw [← two_mul,NativeHalf.top_zero he]
  simp only [contrast,add_assoc,hz,add_zero,neg_sub]

theorem sample_step (j : Pos) (s : K) (v : Body) (g : Term) (A : Mask) {a : ℕ}
    {i : Fin n} (hs : s i = true) (hg : Omits j a i g)
    (hz : (A i j).val.testBit a = false) (z : Q) :
    sample j s v g (changeRows j a {i} A) z = sample j s v g A (z+2^a) := by
  simp only [sample,hg A,phase j a s A i hs hz,Pi.single_add]
  congr 2
  abel

theorem contrast_free (j : Pos) (s : K) (v : Body) (g : Term) {a : ℕ}
    {i : Fin n} (hs : s i = true) (hg : Omits j a i g) :
    Free j a i (fun A x ↦ contrast j s v g A ((x:Q)*2^a)) := by
  intro A hz x
  simp only [contrast,sample_step j s v g A hs hg hz,Nat.cast_succ,add_mul,one_mul]
  rw [add_right_comm _ hiBit]

open PrecisionBudget (position needed readRows)
open NativeWord (ones)

theorem term (hq : q = 2^w) {l b k : ℕ} (hl : l < w) (j : Pos) (s : K) (v : Body) (g : Term)
    (hs : needed k l b ≤ (ones s).card)
    (hf : ∃ V : Finset (Fin w × Fin n), V.card < (l+1)*b ∧ Reads j V g) :
    |𝔼 A, contrast j s v g A 0| ≤ (𝔼 A, 2*mass j s v g A) * (1/2:ℝ)^k := by
  obtain ⟨V,hv,hu⟩ := hf
  obtain ⟨a,ha,hr⟩ := position V hl hv
  obtain ⟨he,ht⟩ := NativeHalf.even_of_width hq (by omega)
  let r := w-1-a.val
  have heq : ((2^r:ℕ):Q)*2^a.val = hiBit := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add,ht,Nat.cast_pow,Nat.cast_ofNat,
      show r+a.val = w-1 by unfold r; omega]
  let S := ones s \ readRows V a
  have hd : k*(4*(2^r)^2) ≤ S.card := by
    have h₁ := Finset.le_card_sdiff (t := ones s) (s := readRows V a)
    have h₂ : k * (4*(2^r)^2) ≤ k * (4*(2^l)^2) := by gcongr
    unfold needed at hs
    unfold S
    omega
  have hh (i) (hi : i ∈ S) : s i = true ∧ Omits j a.val i g := by
    obtain ⟨hi,hx⟩ := Finset.mem_sdiff.mp hi
    exact ⟨(Finset.mem_filter.mp hi).2,hu.omits hq a i (by simpa [readRows] using hx)⟩
  let G := fun (A : Mask) (x : ℕ) ↦ contrast j s v g A ((x:Q)*2^a.val)
  have ho (A : Mask) : OddShift (2^r) (G A) := by
    intro x
    simp only [G,Nat.cast_add,add_mul,heq,contrast_top he]
  have hm := weighted_bound hq a.isLt (by positivity : 0 < 2^r) S hd G
    (fun A ↦ 2*mass j s v g A) ho (fun _ _ ↦ contrast_bound _ _ _ _ _ _)
    (fun i hi ↦ contrast_free j s v g (hh i hi).1 (hh i hi).2)
    (fun i hi A ↦ congrArg (2*·) (mass_eq s v (hh i hi).2 A)) 0
  simpa only [G,Nat.cast_zero,zero_mul] using! hm

end

/-! ## Combining signed components without counting the paths -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "hiBit" => ((q / 2 : ℕ) : ZMod q)

local notation "Term" => BatchTranscript (ZMod q) n m → ℝ

open PrecisionBudget (position needed readRows)
open NativeWord (ones)

variable {I : Type} [Fintype I] {l b k d : ℕ}

/-- Terms can read different positions. The pointwise sum of absolute
values is bounded independently of the number of terms. -/
def Parts (w b d : ℕ) (j : Pos) (F : Test) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : J → Term),
    (∀ X, accept F X = ∑ i, g i X) ∧
    (∀ X, ∑ i, |g i X| ≤ (2:ℝ)^d) ∧
    ∀ i, ∃ V : Finset (Fin w × Fin n), V.card < b ∧ Reads j V (g i)

theorem total (j : Pos) (s : K) (v : Body) (g : I → Term)
    (hg : ∀ X, ∑ i, |g i X| ≤ (2:ℝ)^d) :
    (∑ i, 𝔼 A, 2*mass j s v (g i) A) ≤ 2*((q:ℝ)*2^d) := by
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold mass
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun _ _ ↦ hg _).trans_eq (by
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul])

def rounds (k w d : ℕ) := k+(1+(w+d))

omit [NeZero q] in
theorem scale_cost (hq : q = 2^w) :
    2*((q:ℝ)*2^d) * (1/2:ℝ)^(rounds k w d) = (1/2:ℝ)^k := by
  rw [rounds,hq,Nat.cast_pow,Nat.cast_ofNat,← pow_add,← pow_succ',add_comm 1,pow_add (1/2:ℝ),
    mul_left_comm,← mul_pow]
  norm_num

theorem combine (hq : q = 2^w) (hl : l < w) (j : Pos) (s : K) (v : Body)
    (hs : needed (rounds k w d) l b ≤ (ones s).card)
    (g : I → Term) (hg : ∀ X, ∑ i, |g i X| ≤ (2:ℝ)^d)
    (hu : ∀ i, ∃ V : Finset (Fin w × Fin n), V.card < (l+1)*b ∧ Reads j V (g i)) :
    |𝔼 A, ∑ i, contrast j s v (g i) A 0| ≤ (1/2:ℝ)^k := by
  rw [Finset.expect_sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    term hq hl j s v (g i) hs (hu i)).trans ?_)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (total j s v g hg) (by positivity)).trans_eq (scale_cost hq)

theorem conditional (hq : q = 2^w) (hl : l < w) (j : Pos) (s : K) (v : Body) (F : Test)
    (hs : needed (rounds k w d) l b ≤ (ones s).card) (hf : Parts w ((l+1)*b) d j F) :
    |(𝔼 A, accept F (A,binaryEmbed s ᵥ* A + v)) -
      𝔼 A, accept (after F j hiBit) (A,binaryEmbed s ᵥ* A + v)| ≤ (1/2:ℝ)^k := by
  obtain ⟨J,hJ,g,he,hg,hu⟩ := hf
  have hh (A : Mask) :
      accept (after F j hiBit) (A,binaryEmbed s ᵥ* A + v) =
        accept F (A,binaryEmbed s ᵥ* A + v + Pi.single j hiBit) := by
    simp only [accept,after,bump,Prod.mk_add_mk,add_zero]
  have hr := combine hq hl j s v hs g hg hu
  simp only [contrast,sample,Pi.single_zero,add_zero,zero_add,Finset.sum_sub_distrib,
    Finset.expect_sub_distrib] at hr
  simp only [hh,he]
  exact hr

theorem half (hq : q = 2^w) (hl : l < w) (j : Pos) (s : K) (F : Test)
    (hs : needed (rounds k w d) l b ≤ (ones s).card) (hf : Parts w ((l+1)*b) d j F)
    (χ : ProbComp Q) :
    |run χ s 0 F - run χ s 0 (after F j hiBit)| ≤ (1/2:ℝ)^k := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,add_zero,
    ← HelperEntropy.exchange]
  exact iid_average _ _ _ fun v _ ↦ conditional hq hl j s v F hs hf

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionMass
