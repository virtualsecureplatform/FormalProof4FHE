import FormalProof4FHE.LWE.GSWOneCircularNativeBasisGame

/-! # Sampling binary preimages after choosing a uniform matrix -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeFiber
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## The second moment for arbitrary prescribed binary subset sums -/

section

variable {q n d : ℕ} [NeZero q]
local notation "V" => Fin d → ZMod q
local notation "S" => Fin n → ZMod q
local notation "P" => Matrix (Fin n) (Fin d) (ZMod q)
local notation "K" => Bits n
local notation "G" => (Fintype.card (Fin d → ZMod q) : ℝ)
local notation "B" => (Fintype.card (Bits n) : ℝ)
local notation "Target" => Bits n → Fin d → ZMod q
open NativeBasis (pin pin_value unpin)

def emptyKey (m : ℕ) : Bits m := fun _ ↦ false

theorem available {s : K} (hs : s ≠ emptyKey n) : ∃ i, s i = true := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  exact ⟨i,by simpa [emptyKey] using hi⟩

noncomputable def density (z : Target) (s : K) (C : P) : ℝ :=
  if s ≠ emptyKey n ∧ binaryEmbed s ᵥ* C = z s then G else 0

noncomputable def delta (z : Target) (s : K) (C : P) := density z s C - 1

theorem reweight (z : Target) (s : K) (i : Fin n) (hi : s i = true) (f : P → ℝ) :
    (𝔼 C, density z s C * f C) =
      𝔼 C, f (pin (binaryEmbed s) (Pi.single i 1) (z s) C) := by
  have he : s ≠ emptyKey n := by
    intro h; simp [h,emptyKey] at hi
  have hu : (binaryEmbed s : S) ⬝ᵥ Pi.single i 1 = 1 := by
    simp [dotProduct_single,binaryEmbed,hi]
  rw [← unpin (binaryEmbed s) (Pi.single i 1)]
  simp only [density,and_iff_right he,pin_value _ _ hu]
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_eq_single (z s)]
  · rw [ite_eq_left rfl,← Finset.mul_expect,mul_div_cancel_left₀ _ (by positivity : G ≠ 0)]
  · intro t _ ht
    simp only [ite_eq_right ht,zero_mul,Finset.expect_const Finset.univ_nonempty]
  · simp

theorem cancel (z : Target) (s t : K) {i : Fin n} (hs : s i = true) (ht : t i = false) :
    (𝔼 C : P, delta z s C * delta z t C) = 0 := by
  have he (C : P) :
      delta z t (pin (binaryEmbed s) (Pi.single i 1) (z s) C) = delta z t C := by
    have hh : (binaryEmbed t : S) ⬝ᵥ Pi.single i 1 = 0 := by
      simp [dotProduct_single,binaryEmbed,ht]
    simp only [delta,density,pin,vecMul_add,vecMul_vecMulVec,hh,zero_smul,add_zero]
  simp_rw [show ∀ C : P, delta z s C = density z s C - 1 from fun _ ↦ rfl,sub_mul,one_mul]
  rw [Finset.expect_sub_distrib,reweight z s i hs]
  simp only [he,sub_self]

theorem orthogonal (z : Target) (s t : K) (hne : s ≠ t) :
    (𝔼 C : P, delta z s C * delta z t C) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  · simp_rw [mul_comm (delta z s _)]
    exact cancel z t s ht hs
  exact cancel z s t hs ht

theorem diagonal (z : Target) (s : K) : (𝔼 C : P, delta z s C ^ 2) ≤ G := by
  by_cases hs : s = emptyKey n
  · have hg : (1:ℝ) ≤ G := by exact_mod_cast Fintype.card_pos (α := V)
    simpa [hs,delta,density] using hg
  obtain ⟨i,hi⟩ := available hs
  have he : (𝔼 C, density z s C) = 1 := by
    simpa only [mul_one,Finset.expect_const Finset.univ_nonempty] using
      reweight z s i hi (fun _ ↦ 1)
  have hc (C : P) : delta z s C ^ 2 = (G - 2) * density z s C + 1 := by
    unfold delta density
    split <;> ring
  simp only [hc,Finset.expect_add_distrib,← Finset.mul_expect,he,
    Finset.expect_const Finset.univ_nonempty]
  linarith

theorem moment (z : Target) :
    (𝔼 C : P, (𝔼 s, delta z s C) ^ 2) ≤ G / B := by
  simp only [sq,Finset.expect_mul,Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  rw [Finset.expect_comm,Fintype.expect_eq_sum_div_card,Finset.sum_eq_single s]
  · exact div_le_div_of_nonneg_right (by simpa only [sq] using diagonal z s) (by positivity)
  · exact fun t _ ht ↦ orthogonal z t s ht
  · simp

end

/-! ## Uniform matrices and conditional expectations over their binary preimages -/

section

variable {q n d : ℕ} [NeZero q]
local notation "V" => Fin d → ZMod q
local notation "S" => Fin n → ZMod q
local notation "P" => Matrix (Fin n) (Fin d) (ZMod q)
local notation "K" => Bits n
local notation "G" => (Fintype.card (Fin d → ZMod q) : ℝ)
local notation "B" => (Fintype.card (Bits n) : ℝ)
local notation "Target" => Bits n → Fin d → ZMod q
local notation "Test" => Bits n → Matrix (Fin n) (Fin d) (ZMod q) → ℝ
open NativeBasis (pin pin_value unpin)

def solutions (z : Target) (C : P) :=
  Finset.univ.filter fun s : K ↦ s ≠ emptyKey n ∧ binaryEmbed s ᵥ* C = z s

noncomputable def above (z : Target) (f : Test) (C : P) :=
  𝔼 s ∈ solutions z C, f s C

theorem sum_eq (z : Target) (C : P) (g : K → ℝ) :
    (∑ s, density z s C * g s) = G * ∑ s ∈ solutions z C, g s := by
  rw [solutions,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [density,ite_mul,zero_mul,mul_ite,mul_zero]

theorem identity (z : Target) (f : Test) (C : P) :
    (𝔼 s, density z s C * f s C) - above z f C = (𝔼 s, delta z s C) * above z f C := by
  have h : (solutions z C).card * above z f C = ∑ s ∈ solutions z C, f s C := by
    by_cases he : solutions z C = ∅
    · simp [he]
    have hp : (0 : ℝ) < (solutions z C).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
    rw [above,Finset.expect_eq_sum_div_card,mul_div_cancel₀ _ hp.ne']
  have hc := sum_eq z C (fun _ ↦ (1:ℝ))
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at hc
  simp only [delta,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,sum_eq,hc,← h]
  ring

noncomputable def weighted (z : Target) (f : Test) :=
  𝔼 s, 𝔼 C, density z s C * f s C

noncomputable def conditioned (z : Target) (f : Test) := 𝔼 C, above z f C

theorem comparison (z : Target) (f : Test) (hf : ∀ s C, |f s C| ≤ 1) :
    |weighted z f - conditioned z f| ≤ Real.sqrt (G / B) := by
  rw [weighted,conditioned,Finset.expect_comm,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have he : (𝔼 C : P, |𝔼 s, delta z s C|) ≤ Real.sqrt (G / B) := by
    apply Real.le_sqrt_of_sq_le
    refine (Tangent.mean_square _).trans ?_
    simp only [sq_abs]
    exact moment z
  refine le_trans ?_ he
  apply Finset.expect_le_expect
  intro C _
  rw [identity,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rcases (solutions z C).eq_empty_or_nonempty with h|h
  · simp [above,h]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le h fun s _ ↦ hf s C)

/-- Average over all nonempty secrets, with zero contribution for
the empty secret and no change of denominator. -/
noncomputable def planted (z : Target) (f : Test) :=
  𝔼 s, if hs : ∃ i, s i = true then
    𝔼 C, f s (pin (binaryEmbed s) (Pi.single hs.choose 1) (z s) C) else 0

theorem planted_eq (z : Target) (f : Test) : planted z f = weighted z f := by
  apply Finset.expect_congr rfl
  intro s _
  by_cases hs : ∃ i, s i = true
  · rw [dite_eq_left hs,reweight z s hs.choose hs.choose_spec]
  have he : s = emptyKey n := by by_contra h; exact hs (available h)
  rw [dite_eq_right hs]
  simp [density,he]

theorem distance (z : Target) (f : Test) (hf : ∀ s C, |f s C| ≤ 1) :
    |planted z f - conditioned z f| ≤ Real.sqrt (G / B) := by
  rw [planted_eq]
  exact comparison z f hf

end

section

variable {q n d : ℕ} [NeZero q]
local notation "V" => Fin d → ZMod q
local notation "S" => Fin n → ZMod q
open NativeBasis (pin pin_value unpin)

open NativeBasis (readAt dot_basis basis_self basis_other)

omit [NeZero q] in
theorem reflection (i j : Fin d) (hne : j ≠ i) :
    ∃ L : Matrix (Fin d) (Fin d) (ZMod q),
      L * L = 1 ∧ NativeBasis.basis i ᵥ* L = NativeBasis.basis j ∧
      NativeBasis.basis j ᵥ* L = NativeBasis.basis i := by
  let u : V := NativeBasis.basis i - NativeBasis.basis j
  let v : V := NativeBasis.basis j - NativeBasis.basis i
  let A := vecMulVec u v
  have hi : NativeBasis.basis i ⬝ᵥ u = 1 := by
    rw [show u = NativeBasis.basis i - NativeBasis.basis j from rfl,dotProduct_sub,dot_basis,dot_basis,
      basis_self,basis_other hne,sub_zero]
  have hj : NativeBasis.basis j ⬝ᵥ u = -1 := by
    rw [show u = NativeBasis.basis i - NativeBasis.basis j from rfl,dotProduct_sub,dot_basis,dot_basis,
      basis_self,basis_other (Ne.symm hne),zero_sub]
  have hh : A * A = -A - A := by
    rw [show A = vecMulVec u v from rfl,vecMulVec_mul_vecMulVec,
      show v = NativeBasis.basis j - NativeBasis.basis i from rfl,sub_dotProduct,hj,hi,
      sub_smul,neg_smul,one_smul]
    ext a b
    simp [vecMulVec_apply,mul_sub]
  refine ⟨1 + A,?_,?_,?_⟩
  · rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul,hh]
    abel
  · rw [vecMul_add,vecMul_one,show A = vecMulVec u v from rfl,vecMul_vecMulVec,hi,one_smul]
    dsimp [v]
    abel
  rw [vecMul_add,vecMul_one,show A = vecMulVec u v from rfl,vecMul_vecMulVec,hj,neg_smul,one_smul]
  dsimp [v]
  abel

theorem swap {r : ℕ} (s u : S)
    (f : Matrix (Fin n) (Fin r) (ZMod q) → (Fin r → ZMod q) → ℝ)
    (i j : Fin d) (hne : j ≠ i) :
    readAt s u f (NativeBasis.basis i) (NativeBasis.basis j) =
      readAt s u f (NativeBasis.basis j) (NativeBasis.basis i) := by
  obtain ⟨L,hl,hi,hj⟩ := reflection (q := q) i j hne
  have h := NativeBasis.reindex s u f (NativeBasis.basis i) (NativeBasis.basis j) L L hl
  rwa [hi,hj,eq_comm] at h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeFiber
