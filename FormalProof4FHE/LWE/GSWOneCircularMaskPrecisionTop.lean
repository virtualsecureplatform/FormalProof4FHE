import FormalProof4FHE.LWE.GSWOneCircularMaskPrecisionRows

/-! # Mask precision and the cost of adding half the modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskPrecision
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativePublic (run bump)
open NativeHalf (after applyStep)
open NativeBias (uniform_average iid_average)

/-! ## An unread active mask bit advances the response -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "hiBit" => ((q / 2 : ℕ) : ZMod q)

open NativeParity (accept)
open Extrapolate (score)

def Blind (j : Pos) (a : ℕ) (i : Fin n) (F : Test) : Prop :=
  ∀ A y, F (changeRows j a {i} A,y) = F (A,y)

theorem phase (j : Pos) (a : ℕ) (s : K) (A : Mask) (i : Fin n)
    (hs : s i = true) (hz : (A i j).val.testBit a = false) :
    binaryEmbed s ᵥ* changeRows j a {i} A = binaryEmbed s ᵥ* A + Pi.single j (2^a : Q) := by
  funext l
  simp only [vecMul,dotProduct,Pi.add_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun r ↦ binaryEmbed s r * A r l) (Finset.mem_univ i)]
  have hh (r : Fin n) (hr : r ∈ Finset.univ.erase i) :
      changeRows j a {i} A r l = A r l :=
    elsewhere _ _ _ _ (by simp [(Finset.mem_erase.mp hr).1])
  have he := Finset.sum_congr rfl (fun r hr ↦ congrArg (binaryEmbed s r * ·) (hh r hr))
  rw [he]
  by_cases hl : l = j
  · subst l
    rw [at_row j a _ A i (by simp),flip_add hz]
    simp [binaryEmbed,hs]
    abel
  simp [changeRows,hl]

noncomputable def shifted (j : Pos) (a : ℕ) (s : K) (F : Test) (v : Body)
    (A : Mask) (x : ℕ) :=
  accept F (A,binaryEmbed s ᵥ* A + v + Pi.single j ((x:Q)*2^a))

omit [NeZero q] in
theorem shifted_range (j : Pos) (a : ℕ) (s : K) (F : Test) (v : Body)
    (A : Mask) (x : ℕ) : shifted j a s F v A x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem shifted_free (j : Pos) (a : ℕ) (s : K) (F : Test) (v : Body) (i : Fin n)
    (hs : s i = true) (hb : Blind j a i F) : Free j a i (shifted j a s F v) := by
  intro A hz x
  simp only [shifted,accept,phase j a s A i hs hz,Nat.cast_add,Nat.cast_one,
    add_mul,one_mul,Pi.single_add]
  rw [hb A _]
  congr 4
  abel

omit [NeZero q] in
theorem Blind.after {j : Pos} {a : ℕ} {i : Fin n} {F : Test}
    (h : Blind j a i F) (z : Q) : Blind j a i (after F j z) := by
  intro A v
  simp only [NativeHalf.after,bump,Prod.mk_add_mk,add_zero,h A]

omit [NeZero q] in
theorem shifted_add (j : Pos) (a : ℕ) (s : K) (F : Test) (v : Body)
    (A : Mask) (T x : ℕ) :
    shifted j a s F v A (x+T) = shifted j a s (after F j ((T:Q)*2^a)) v A x := by
  simp only [shifted,accept,after,bump,Prod.mk_add_mk,add_zero,Nat.cast_add,add_mul,
    Pi.single_add,add_assoc]

omit [NeZero q] in
theorem after_twice (he : q = 2*(q/2)) (j : Pos) (F : Test) :
    after (after F j hiBit) j hiBit = F := by
  funext X
  simp only [after,NativeParity.twice he]

end

/-! ## A small response gap from unread bits at one position -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Rows" => Finset (Fin n)
local notation "Body" => Fin m → ZMod q
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "hiBit" => ((q / 2 : ℕ) : ZMod q)

open NativeParity (accept)
open Extrapolate (score)

theorem given_noise (hq : q = 2^w) (he : q = 2*(q/2))
    {a k T : ℕ} (ha : a < w) (ht : 0 < T) (htop : (T:Q)*2^a = hiBit)
    (j : Pos) (s : K) (F : Test) (v : Body) (S : Rows) (hs : k*(4*T^2) ≤ S.card)
    (hf : ∀ i ∈ S, s i = true ∧ Blind j a i F) :
    |(𝔼 A, accept F (A,binaryEmbed s ᵥ* A + v)) -
      𝔼 A, accept (after F j hiBit) (A,binaryEmbed s ᵥ* A + v)| ≤ (1/2:ℝ)^k := by
  let G := fun (A : Mask) (x : ℕ) ↦
    shifted j a s F v A x - shifted j a s (after F j hiBit) v A x
  have ho (A : Mask) : OddShift T (G A) := by
    intro x
    simp only [G,shifted_add j a s _ v A T x,htop,after_twice he,neg_sub]
  have hb (A : Mask) (x : ℕ) : |G A x| ≤ 1 := by
    have h := shifted_range j a s F v A x
    have h' := shifted_range j a s (after F j hiBit) v A x
    exact abs_sub_le_iff.mpr ⟨by linarith [h.2,h'.1],by linarith [h.1,h'.2]⟩
  have hu (i : Fin n) (hi : i ∈ S) : Free j a i G := by
    obtain ⟨hi',hu'⟩ := hf i hi
    intro A hA x
    exact congrArg₂ (· - ·) (shifted_free j a s F v i hi' hu' A hA x)
      (shifted_free j a s _ v i hi' (hu'.after _) A hA x)
  simpa only [G,shifted,Nat.cast_zero,zero_mul,Pi.single_zero,add_zero,
    Finset.expect_sub_distrib] using! cancellation hq ha ht S hs G ho hb hu 0

theorem half_shift (hq : q = 2^w) (he : q = 2*(q/2))
    {a k T : ℕ} (ha : a < w) (ht : 0 < T) (htop : (T:Q)*2^a = hiBit)
    (j : Pos) (s : K) (F : Test) (χ : ProbComp Q) (S : Rows) (hs : k*(4*T^2) ≤ S.card)
    (hf : ∀ i ∈ S, s i = true ∧ Blind j a i F) :
    |run χ s 0 F - run χ s 0 (after F j hiBit)| ≤ (1/2:ℝ)^k := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,add_zero,
    ← HelperEntropy.exchange]
  exact iid_average _ _ _ fun v _ ↦ given_noise hq he ha ht htop j s F v S hs hf

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskPrecision
