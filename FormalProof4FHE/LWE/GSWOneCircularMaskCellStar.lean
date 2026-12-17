import FormalProof4FHE.LWE.GSWOneCircularMaskCellCircuit

/-! # Removing every product incident to the selected mask coordinate -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Star
open Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "J" => jointLayout g n p

/-- Only distinct endpoints outside the selected coordinate contribute. -/
def residual (s : Bits n) (c : Fin M) : Raw :=
  (0, fun u ↦ match owner g p u, (J).coordinate u with
    | some a, some b =>
      if a = b ∨ (J).coordinate c = some a ∨ (J).coordinate c = some b then 0
      else -(binaryEmbed s a * (binaryEmbed s b * (J).weight u))
    | _, _ => 0)

/-- The public translation does not use any secret bits. -/
def restore (c : Fin M) : Raw :=
  (fun i u ↦ match owner g p u, (J).coordinate u with
    | some a, none => if a = i then -(J).weight u else 0
    | some a, some b =>
      if a = b ∨ (J).coordinate c = some b then
        if a = i then (J).weight u else 0
      else if (J).coordinate c = some a ∧ b = i then (J).weight u else 0
    | _, _ => 0, 0)

theorem clean (s : Bits n) (c u : Fin M)
    (h : (J).coordinate u = (J).coordinate c ∨ owner g p u = (J).coordinate c ∨
      (J).coordinate u = owner g p u ∨ (J).coordinate u = none ∨ owner g p u = none) :
    (residual g p s c).2 u = 0 := by
  cases ha : owner g p u <;> cases hb : (J).coordinate u <;> simp [residual,ha,hb]
  simp only [ha,hb,Option.some.injEq,reduceCtorEq,or_false] at h
  rcases h with h|h|h <;> simp [← h]

theorem active (s : Bits n) (c : Fin M) (i : Fin n)
    (hi : (J).coordinate c = some i) (hs : s i = true) :
    vecMul (binaryEmbed s) (stamp g p s).1 - (stamp g p s).2 =
      vecMul (binaryEmbed s) (residual g p s c + restore g p c).1 -
        (residual g p s c + restore g p c).2 := by
  funext u
  have hm : jointMessages g s u = (owner g p u).elim 0 (binaryEmbed s) := by
    refine Fin.addCases (m := p) (n := n * ((n+1)*g.levels)) (fun j ↦ ?_) (fun k ↦ ?_) u <;>
      simp [jointMessages, owner, selfKeyMessages]
  simp only [Prod.fst_add,Prod.snd_add,vecMul_add,Pi.sub_apply]
  cases ha : owner g p u with
  | none =>
    simp [vecMul,dotProduct,stamp,maskShift,bodyShift,hm,ha,restore,residual]
  | some a =>
    cases hb : (J).coordinate u with
    | none =>
      simp [vecMul,dotProduct,stamp,maskShift,bodyShift,hm,ha,hb,restore,residual,mul_ite]
    | some b =>
      by_cases hab : a = b
      · subst b
        simp [vecMul,dotProduct,stamp,maskShift,bodyShift,hm,ha,hb,restore,residual,mul_ite]
        cases hx : s a <;> simp [binaryEmbed,hx]
      by_cases hib : i = b
      · subst b
        simp [vecMul,dotProduct,stamp,maskShift,bodyShift,hm,ha,hb,restore,residual,mul_ite,hi,
          binaryEmbed,hs]
      by_cases hia : i = a
      · subst a
        simp [vecMul,dotProduct,stamp,maskShift,bodyShift,hm,ha,hb,restore,residual,mul_ite,hi,
          hib,binaryEmbed,hs]
      simp [vecMul,dotProduct,stamp,maskShift,bodyShift,hm,ha,hb,restore,residual,mul_ite,hi,
        hab,hib,hia]
      ring

theorem replace (s : Bits n) (c : Fin M) (z : ZMod q) :
    contrast χ g p D s c z (stamp g p s) =
      contrast χ g p D s c z (residual g p s c + restore g p c) := by
  by_cases h : ∃ i, (J).coordinate c = some i ∧ s i = true
  · obtain ⟨i,hi,hs⟩ := h
    have he := active g p s c i hi hs
    unfold contrast
    rw [absorb χ g p D s _ _ he]
    congr 1
    apply absorb
    simp only [Prod.fst_add, Prod.snd_add, vecMul_add, add_sub_add_comm, he]
  have hz : MaskCell.phase g p s c z = 0 := by
    funext u
    cases he : (J).coordinate c with
    | none => simp [MaskCell.phase, he]
    | some i =>
      have hs : s i = false := Bool.eq_false_iff.mpr fun hi ↦ h ⟨i,he,hi⟩
      simp [MaskCell.phase, he, binaryEmbed, hs]
  have ht (U : Raw) : contrast χ g p D s c z U = 0 := by
    apply sub_eq_zero.mpr
    apply absorb
    rw [Prod.fst_add, Prod.snd_add, vecMul_add, phase_eq, hz, bodies, add_zero, add_zero]
  rw [ht,ht]

def batch (c : Fin M) (randomize : Bool) : ProbComp Raw := do
  let s ← $ᵗ Bits n
  let y ← $ᵗ ZMod q
  let X ← Twin.fixed χ M s
  return X + residual g p s c + bump g p c (if randomize then y else 0)

def read (c : Fin M) (H : Raw) (X : Raw) :=
  liftObserver g n p D (X + restore g p c + H)

theorem batch_score (c : Fin M) (b : Bool) (H : Raw) :
    score (batch χ g p c b) (read g p D c H) =
      𝔼 s, 𝔼 y, score (Twin.fixed χ M s) (MaskCell.offset g p D
        (residual g p s c + restore g p c + bump g p c (if b then y else 0) + H)) := by
  unfold score batch
  simp only [bind_assoc, pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have he (X : Raw) : read g p D c H
      (X + residual g p s c + bump g p c (if b then y else 0)) =
      MaskCell.offset g p D (residual g p s c + restore g p c +
        bump g p c (if b then y else 0) + H) X := by
    unfold read MaskCell.offset
    congr 1
    abel
  simp_rw [he]

def compare (c : Fin M) (z : ZMod q) :=
  signed 0 (read g p D c 0) (read g p D c (shift g p {c} (fun _ ↦ z)))

theorem gap_at (c : Fin M) (z : ZMod q) :
    delta (batch χ g p c false) (batch χ g p c true) (compare g p D c z) =
    delta (sample χ g p c false) (sample χ g p c true) (compareAt g p D c z) := by
  have ht (b : Bool) :
      score (batch χ g p c b) (read g p D c 0) -
      score (batch χ g p c b) (read g p D c (shift g p {c} (fun _ ↦ z))) =
      𝔼 s, 𝔼 y, contrast χ g p D s c z
        (residual g p s c + restore g p c + bump g p c (if b then y else 0)) := by
    rw [batch_score, batch_score, ← Finset.expect_sub_distrib]
    simp only [← Finset.expect_sub_distrib, add_zero, contrast]
  have hz : bump g p c 0 = 0 := by ext <;> simp [bump]
  have hf := ht false
  have hu := ht true
  simp only [Bool.false_eq_true, ite_false, hz, add_zero, Finset.expect_const Finset.univ_nonempty,
    ← replace] at hf
  simp only [ite_true, uniform_cancel, Finset.expect_const Finset.univ_nonempty] at hu
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [MaskCell.gap_at, compare, delta_signed, delta, delta, ← hf]
  linear_combination -hu

variable [NeZero (errorCount g n p)]

def draw (b : Bool) : ProbComp (Fin M × Raw) := do
  let c ← $ᵗ Fin M
  let X ← batch χ g p c b
  return (c, X)

def test (Y : Fin M × Raw) :=
  Color.mix (compare g p (observer g p D) Y.1) Y.2

theorem draw_score (b : Bool) :
    score (draw (n := n) χ g p b) (test g p D) =
      𝔼 c, score (batch χ g p c b) (Color.mix (compare g p (observer g p D) c)) := by
  unfold score draw
  simp only [bind_assoc, pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]
  rfl

noncomputable def gap :=
  delta (draw (n := n) χ g p false) (draw (n := n) χ g p true) (test g p D)

theorem gap_eq : gap χ g p D = ordinaryGap χ g p D := by
  have h := gap_at χ g p (observer g p D)
  unfold delta at h
  rw [gap,ordinaryGap,delta,delta,draw_score,draw_score,joint_score,joint_score]
  simp only [Square.mix_score,← Finset.expect_sub_distrib,h]

omit [NeZero M] in
/-- The extra quadratic signal is independent of the selected secret bit.
The underlying ordinary LWE batch still uses the full secret. -/
theorem independent (s t : Bits n) (c : Fin M)
    (h : ∀ i, (J).coordinate c ≠ some i → s i = t i) :
    residual g p s c = residual g p t c := by
  apply Prod.ext
  · rfl
  funext u
  cases ha : owner g p u with
  | none => simp [residual,ha]
  | some a =>
    cases hb : (J).coordinate u with
    | none => simp [residual,ha,hb]
    | some b =>
      by_cases h1 : (J).coordinate c = some a
      · simp [residual,ha,hb,h1]
      by_cases h2 : (J).coordinate c = some b
      · simp [residual,ha,hb,h2]
      simp [residual,ha,hb,binaryEmbed,h a h1,h b h2]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Reorder.Block.Fixed.Circuit (Small)
open IntervalCover.Circuit (HardAt)

local instance count_pos (k : ℕ) : NeZero (count k) :=
  ⟨by unfold Security.count errorCount publicSamples; omega⟩

variable (A : ∀ k, ViewObserver k) {P : Polynomial ℕ} {a : ℕ → ℕ}

noncomputable def remaining (k : ℕ) :=
  gap (fresh k) (native k) (publicSamples k) (A k)

theorem circular_iff (hd : Small A P) (hl : HardAt a) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining A k|) := by
  rw [Circuit.ordinary_iff A hd hl]
  simp only [remaining,gap_eq,ordinary]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Star
