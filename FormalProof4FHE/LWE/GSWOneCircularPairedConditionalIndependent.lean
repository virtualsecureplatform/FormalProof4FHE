import FormalProof4FHE.LWE.GSWOneCircularPairedBitsSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeConditionalSecurity

/-! # Uniformity of converted samples away from exceptional secrets -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedConditional

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard width)
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open StoredParity.Circuit (Circular)
open NativeCoupled (mirror layout unwrap unfoldMask response sample)
open NativeTranspose (times transposed exchange)
open NativeExtend (medium)
open NativeLinearHint (offset coeffs combine test)
open Sketch (accept)
open Extrapolate (score)
open BoundedMoment

/-! ## The phase difference for two distinct secrets -/

section

variable {n m q : ℕ} [NeZero q]
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m

open NativePublic (rowMask row_phase)

def correction (s t : K) (T : Box) : Body :=
  binaryEmbed s ᵥ* times T s - binaryEmbed t ᵥ* times T s

omit [NeZero q] in
theorem correction_add (s t : K) (T U : Box) :
    correction s t (T+U) = correction s t T + correction s t U := by
  have he : times (T+U) s = times T s + times U s := by
    ext i j
    simp only [times,of_apply,Matrix.add_apply,Pi.add_apply,vecMul_add]
  simp only [correction,he,vecMul_add]
  abel

def cell (i j : Fin n) (v : Body) : Box :=
  fun r ↦ if r = i then rowMask j v else 0

omit [NeZero q] in
theorem cell_times (s : K) (i j : Fin n) (hj : s j = true) (v : Body) :
    times (cell i j v) s = rowMask i v := by
  ext r c
  by_cases h : r = i
  · subst r
    simp only [times,cell,of_apply,ite_true,row_phase,hj]
    simp [rowMask]
  simp only [times,cell,of_apply,ite_eq_right h,vecMul_zero,Pi.zero_apply]
  simp [rowMask,h]

omit [NeZero q] in
theorem onto (s t : K) (hs : ∃ j, s j = true) (ht : t ≠ s) (v : Body) :
    ∃ T : Box, correction s t T = v := by
  obtain ⟨j,hj⟩ := hs
  obtain ⟨i,hi⟩ : ∃ i, t i ≠ s i := not_forall.mp (mt funext ht)
  refine ⟨cell i j (if s i then v else -v),?_⟩
  rw [correction,cell_times _ _ _ hj,row_phase,row_phase]
  cases ha : s i <;> cases hb : t i <;> simp_all

theorem uniform (s t : K) (hs : ∃ j, s j = true) (ht : t ≠ s) (F : (Body) → ℝ) :
    (𝔼 T : Box, F (correction s t T)) = 𝔼 v, F v := by
  have he (v : Body) :
      (𝔼 T : Box, F (correction s t T + v)) = 𝔼 T : Box, F (correction s t T) := by
    obtain ⟨U,rfl⟩ := onto s t hs ht v
    simp only [← correction_add]
    exact Fintype.expect_equiv (Equiv.addRight U) _ _ fun _ ↦ rfl
  have ha (T : Box) : (𝔼 v, F (correction s t T + v)) = 𝔼 v, F v :=
    Fintype.expect_equiv (Equiv.addLeft (correction s t T)) _ _ fun _ ↦ rfl
  have hh := Finset.expect_comm (Finset.univ : Finset (Body)) (Finset.univ : Finset (Box))
    (fun v T ↦ F (correction s t T + v))
  simpa only [he,ha,Finset.expect_const Finset.univ_nonempty] using hh

theorem distribution (s t : K) (hs : ∃ j, s j = true) (ht : t ≠ s)
    (D : Mask) (z : Body) (F : Raw → ℝ) :
    (𝔼 T : Box, 𝔼 A : Mask,
      F (A + (transposed T t - times T s) + D,binaryEmbed s ᵥ* A + z)) = 𝔼 X, F X := by
  have he (T : Box) :
      (𝔼 A : Mask, F (A + (transposed T t - times T s) + D,binaryEmbed s ᵥ* A + z)) =
        𝔼 B : Mask, F (B + D,binaryEmbed s ᵥ* B + z + correction s t T) := by
    refine Fintype.expect_equiv (Equiv.addRight (transposed T t - times T s)) _ _ fun A ↦ ?_
    simp only [Equiv.coe_addRight,vecMul_add,vecMul_sub,exchange,correction]
    congr 2
    abel
  simp only [he]
  rw [Finset.expect_comm,NativePad.avg_prod]
  refine Fintype.expect_equiv (Equiv.addRight D) _ _ fun B ↦ ?_
  rw [uniform s t hs ht (fun v ↦ F (B+D,binaryEmbed s ᵥ* B + z + v))]
  exact Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ᵥ* B + z)) _ _ fun _ ↦ rfl

end

/-! ## The stored conversion is uniform for distinct secrets with a nonzero first secret -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "offer" => ViewObserver k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "η" => medium k

theorem converted (E T : Box) (s t : K) (A B : Mask) (e f : Long) (z : Body) :
    combine k (response T A s e) (response (mirror E T) B t f) z =
      (A + (transposed T t - times T s) +
        (times E t + (unwrap f).1 - (unwrap e).1 - coeffs k none),
       binaryEmbed s ᵥ* A + ((unwrap e).2 + z)) := by
  dsimp only [combine,response]
  rw [NativeCoupled.expose,NativeCoupled.linear,NativeCoupled.linear]
  simp only [Prod.fst_add,Prod.snd_add,NativeCoupled.form,NativeCoupled.mirror_times]
  congr 1 <;> abel

theorem exact_mean (E : Box) (D : offer) (s t : K) (hs : ∃ j, s j = true)
    (ht : t ≠ s) (B : Mask) (e f : Long) (z : Body) :
    (𝔼 T : Box, 𝔼 A : Mask,
      accept (D (save (combine k (response T A s e) (response (mirror E T) B t f) z)))) =
      score idealView D := by
  rw [NativePublic.ideal_eq]
  simp only [converted,score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact distribution s t hs ht (times E t + (unwrap f).1 - (unwrap e).1 - coeffs k none)
    ((unwrap e).2 + z) (fun X ↦ accept (D (save X)))

theorem distinct (E : Box) (D : offer) (s t : K) (hs : ∃ j, s j = true) (ht : t ≠ s) :
    sample η E (test k D) s t = score idealView D := by
  unfold sample
  simp only [test,Sketch.accept,PartialSearch.event,← HelperEntropy.exchange]
  have he (B : Mask) (e f : Long) (z : Body) := exact_mean k E D s t hs ht B e f z
  simp only [Sketch.accept] at he
  simp only [he,expectation_const,Finset.expect_const Finset.univ_nonempty]

end

/-! ## The zero secret and the collision probability -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "half" n:arg => (1 / 2 : ℝ)^n

theorem single (a : K) : (𝔼 s, if s = a then (1:ℝ) else 0) = half n := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [Bits]

theorem exceptions (F : K → K → ℝ) (h : ∀ s t, |F s t| ≤ 1)
    (c : ℝ) (hc : |c| ≤ 1) {ε : ℝ} (hp : 0 ≤ ε)
    (he : ∀ s t, (∃ j, s j = true) → t ≠ s → |F s t - c| ≤ ε) :
    (𝔼 s, |(𝔼 t, F s t) - c|) ≤ ε + 4 * half n := by
  let v : K := fun _ ↦ false
  have ha (s t : K) : |F s t - c| ≤ ε +
      2 * ((if s = v then (1:ℝ) else 0) + (if t = s then (1:ℝ) else 0)) := by
    have hu := (abs_sub _ _).trans (add_le_add (h s t) hc)
    by_cases hs : s = v
    · rw [ite_eq_left hs]
      split <;> linarith
    rw [ite_eq_right hs]
    split
    · linarith
    next ht =>
      have hh : ∃ j, s j = true := by
        by_contra! h
        apply hs
        exact funext fun j ↦ Bool.eq_false_of_not_eq_true (h j)
      simpa using he s t hh ht
  refine le_trans (b := 𝔼 s : K, 𝔼 t : K, (ε + 2 *
    ((if s = v then (1:ℝ) else 0) + (if t = s then (1:ℝ) else 0)))) ?_ ?_
  · refine Finset.expect_le_expect fun s _ ↦ ?_
    rw [← Finset.expect_const (s := (Finset.univ : Finset K)) Finset.univ_nonempty c,
      ← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun t _ ↦ ha s t)
  simp only [Finset.expect_add_distrib,← Finset.mul_expect,single,
    Finset.expect_const Finset.univ_nonempty]
  linarith

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedConditional
