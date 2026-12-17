import FormalProof4FHE.LWE.GSWOneCircularMaskCellStar

/-! # Eliminating the selected secret coordinate from the auxiliary sample -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Star.Pin
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "J" => jointLayout g n p

def pin (s : Bits n) (i : Fin n) (b : Bool) := Function.update s i b

theorem halves (F : Bits n → ℝ) (i : Fin n) :
    2 * (𝔼 s, F s) = 𝔼 s, (F (pin s i false) + F (pin s i true)) := by
  let f := fun s : Bits n ↦ pin s i (!(s i))
  have hf : Function.Involutive f := by
    intro s
    funext j
    by_cases h : j = i <;> simp [f,pin,h]
  have he : (𝔼 s, F s) = 𝔼 s, F (f s) :=
    (Fintype.expect_equiv hf.toPerm _ _ fun _ ↦ rfl).symm
  rw [two_mul]
  calc
    _ = (𝔼 s, F s) + 𝔼 s, F (f s) := congrArg ((𝔼 s, F s) + ·) he
    _ = _ := by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_congr rfl fun s _ ↦ ?_
      have h : pin s i (s i) = s := Function.update_eq_self i s
      cases hs : s i <;> simp [f,hs] at h ⊢ <;> rw [h]
      ring

omit [NeZero q] in
theorem row (s : Bits n) (i : Fin n) (A : Masks q n M) :
    vecMul (binaryEmbed (pin s i true)) A =
      vecMul (binaryEmbed (pin s i false)) A + A i := by
  have he : (binaryEmbed (pin s i true) : Fin n → ZMod q) =
      binaryEmbed (pin s i false) + fun j ↦ if i = j then 1 else 0 := by
    funext j
    by_cases h : j = i <;> simp [h,Ne.symm,binaryEmbed,pin]
  rw [he,add_vecMul]
  congr 1
  funext u
  simp [vecMul,dotProduct,ite_mul]

def extend (i : Fin n) (X : Raw) : Raw := (X.1,X.2 + X.1 i)

/-- All dependence on the secret is through the n−1 unpinned bits. -/
def auxiliary (i : Fin n) (c : Fin M) (s : Bits n) : ProbComp Raw := do
  let t := pin s i false
  let X ← Twin.fixed χ M t
  return X + residual g p t c

def evaluate (i : Fin n) (c : Fin M) (H : Raw) (X : Raw) :=
  read g p D c H (extend g p i X)

theorem active_score (i : Fin n) (c : Fin M) (hi : (J).coordinate c = some i)
    (s : Bits n) (H : Raw) :
    score (auxiliary χ g p i c s) (evaluate g p D i c H) =
      score (Twin.fixed χ M (pin s i true)) (MaskCell.offset g p D
        (residual g p (pin s i true) c + restore g p c + H)) := by
  have he : residual g p (pin s i true) c = residual g p (pin s i false) c := by
    apply independent
    intro j hj
    have h : j ≠ i := by rintro rfl; exact hj hi
    simp [pin,h]
  rw [he]
  unfold score auxiliary
  simp only [Twin.fixed,bind_assoc,pure_bind,row]
  have hm (A : Masks q n M) (f : Fin M → ZMod q) :
      extend g p i ((A,vecMul (binaryEmbed (pin s i false)) A + f) +
        residual g p (pin s i false) c) =
      (A,vecMul (binaryEmbed (pin s i false)) A + A i + f) +
        residual g p (pin s i false) c := by
    apply Prod.ext
    · rfl
    simp only [extend, Prod.snd_add, Prod.fst_add, residual, add_zero]
    abel
  simp only [evaluate,hm,read,MaskCell.offset,add_assoc]

noncomputable def difference (c : Fin M) (z : ZMod q) :=
  ((J).coordinate c).elim (0 : ℝ) fun i ↦
    𝔼 s, (score (auxiliary χ g p i c s) (evaluate g p D i c 0) -
      score (auxiliary χ g p i c s) (evaluate g p D i c (shift g p {c} (fun _ ↦ z))))

theorem inactive_contrast (s : Bits n) (c : Fin M) (z : ZMod q)
    (h : ∀ i, (J).coordinate c = some i → s i = false) :
    contrast χ g p D s c z (stamp g p s) = 0 := by
  have hz : MaskCell.phase g p s c z = 0 := by
    funext u
    cases he : (J).coordinate c with
    | none => simp [MaskCell.phase,he]
    | some i => simp [MaskCell.phase,he,binaryEmbed,h i he]
  apply sub_eq_zero.mpr
  apply absorb
  rw [Prod.fst_add, Prod.snd_add, vecMul_add, phase_eq, hz, bodies, add_zero, add_zero]

theorem twice (c : Fin M) (z : ZMod q) :
    2 * (score (real g n p χ) D -
      score (real g n p χ) (fun X ↦ D (modify g p c z X))) = difference χ g p D c z := by
  rw [original_gap,difference]
  cases he : (J).coordinate c with
  | none =>
    have hz (s : Bits n) := inactive_contrast χ g p D s c z (by simp [he])
    simp [hz]
  | some i =>
    rw [halves _ i]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    rw [inactive_contrast _ _ _ _ _ _ _ (by simp [he,pin]),zero_add,Star.replace]
    simp only [contrast,active_score χ g p D i c he,add_zero]

variable [NeZero (errorCount g n p)]

noncomputable def gap :=
  𝔼 c, 𝔼 z, difference χ g p (observer g p D) c z

theorem gap_eq : gap χ g p D = 2 * bias χ g p D := by
  unfold gap
  simp only [← twice,← Finset.mul_expect,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]
  rw [bias,delta,one_score]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Reorder.Block.Fixed.Circuit (Small)
open IntervalCover.Circuit (HardAt)

local instance count_pos (k : ℕ) : NeZero (count k) :=
  ⟨by unfold count errorCount publicSamples; omega⟩

variable (A : ∀ k, ViewObserver k) {P : Polynomial ℕ} {a : ℕ → ℕ}

noncomputable def remaining (k : ℕ) :=
  gap (fresh k) (native k) (publicSamples k) (A k)

theorem circular_iff (hd : Small A P) (hl : HardAt a) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining A k|) := by
  rw [Circuit.single_iff A hd hl]
  have he (k : ℕ) : |remaining A k| = 2 * |MaskCell.single A k| := by
    rw [remaining,gap_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rfl
  simp_rw [he,two_mul]
  constructor
  · intro h
    exact negligible_ofReal_add h h
  · intro h
    refine negligible_of_le ?_ h
    intro k
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (abs_nonneg _))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Star.Pin
