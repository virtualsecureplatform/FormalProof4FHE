import FormalProof4FHE.LWE.GSWOneCircularHighMasksSecurity

/-! # Comparison by the expected width of upper and lower bounds on uniform inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskBounds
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
open TFHE.NoiseBounds
open VisibleBodies (Fits)

open HighMasks (ReadsHigh)
open NativeHints (record)

/-! ## Uniform comparison with all low mask parts visible -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "mid" => NativePublic.run (fresh k)
local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "obsGap" s:arg v:arg z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,v) F - NativePublic.run (fresh k) s (0,z) F|

local notation "Rows" => Finset (Fin (dimension k))
local notation "out" T:arg => NativeHints.Label k T
local notation "loan" r:arg => ((dimension k:ℝ)+1)^r
variable {m d b : ℕ}
local notation "chosen" T:arg a:arg s:arg => (NativeHints.record k T s, a s)
local notation "Δ" s:arg V:arg Z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,V s) F - NativePublic.run (fresh k) s (0,Z s) F|

local notation "allCols" => fun _ : Fin (count k) ↦ true

variable {L : Type} [Fintype L]
local notation "actual" s:arg V:arg H:arg => NativePublic.run (fresh k) s (0,V s) H
local notation "slack" => HighMasks.bound k
local notation "prior" => score ($ᵗ HelperEntropy.Observation k)
variable {r : ℕ}

theorem phases (hk : 1 ≤ k) (T : Rows) (hf : Fits k T.card m d b r)
    (hl : (Fintype.card L : ℝ) = loan r) (a : Ks → L)
    (F : out T × L → Raw) (ha : ∀ l, ReadsHigh k T (allCols) (F l) m d b)
    (V Z : phaseOf) :
    (𝔼 s, Δ s V Z (F (chosen T a s))) ≤ slack := by
  have ht := LowMasks.finite k hk T a F V Z
    (fun A l ↦ VisibleBodies.all_columns k (HighMasks.visible k (ha l) A))
  rw [hl] at ht
  exact ht.trans (add_le_add le_rfl (add_le_add (VisibleBodies.cap k hf) le_rfl))

theorem center (s : Ks) (F : Raw) : (𝔼 v : Y, mid s (0,v) F) = prior F := by
  simpa only [add_zero] using NativePublic.all_random (fresh k) s 0 F

theorem ideal (hk : 1 ≤ k) (T : Rows) (hf : Fits k T.card m d b r)
    (hl : (Fintype.card L : ℝ) = loan r) (a : Ks → L)
    (F : out T × L → Raw) (ha : ∀ l, ReadsHigh k T (allCols) (F l) m d b)
    (V : phaseOf) :
    (𝔼 s, |actual s V (F (chosen T a s)) - prior (F (chosen T a s))|) ≤ slack := by
  have hh (s : Ks) (v : Y) (G : Raw) :
      |mid s (0,v) G - prior G| ≤ 𝔼 z : Y, obsGap s v z G := by
    conv_lhs =>
      rw [← center k s,← Finset.expect_const (s := (Finset.univ : Finset (Y)))
        Finset.univ_nonempty (mid s (0,v) G),← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  refine (Finset.expect_le_expect fun s _ ↦ hh s (V s) (F (chosen T a s))).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun z _ ↦ phases k hk T hf hl a F ha V (fun _ ↦ z)

end

/-! ## Upper and lower bounds with a mean width on independent uniform inputs -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "mid" => NativePublic.run (fresh k)
local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "Rows" => Finset (Fin (dimension k))
local notation "out" T:arg => NativeHints.Label k T
local notation "loan" r:arg => ((dimension k:ℝ)+1)^r
variable {m d b : ℕ}
local notation "chosen" T:arg a:arg s:arg => (NativeHints.record k T s, a s)
local notation "Δ" s:arg V:arg Z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,V s) F - NativePublic.run (fresh k) s (0,Z s) F|

variable {L : Type} [Fintype L]
local notation "slack" => HighMasks.bound k
local notation "prior" => score ($ᵗ HelperEntropy.Observation k)
variable {r : ℕ}

local notation "short" T:arg H:arg m:arg d:arg b:arg =>
  HighMasks.ReadsHigh k T (fun _ ↦ true) H m d b
local notation "δat" s:arg V:arg G:arg =>
  |NativePublic.run (fresh k) s (0,V s) G - score ($ᵗ HelperEntropy.Observation k) G|

theorem difference {x y a b c d u v e : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (hw : v - u ≤ e) :
    |x - y| ≤ (|a-u| + |b-v|) + (|c-u| + |d-v|) + e := by
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [hx.2,hy.1,hw,le_abs_self (b-v),neg_le_abs (c-u),
      abs_nonneg (a-u),abs_nonneg (d-v)]
  linarith only [hx.1,hy.2,hw,le_abs_self (d-v),neg_le_abs (a-u),
    abs_nonneg (c-u),abs_nonneg (b-v)]

def Between (F G H : Raw) (e : ℝ) :=
  (∀ X, ac G X ≤ ac F X ∧ ac F X ≤ ac H X) ∧ prior H - prior G ≤ e

theorem point (s : Ks) (V Z : phaseOf) {F G H : Raw} {e : ℝ} (ht : Between k F G H e) :
    Δ s V Z F ≤ (δat s V G + δat s V H) + (δat s Z G + δat s Z H) + e := by
  have hm (v : Y) : mid s (0,v) G ≤ mid s (0,v) F ∧ mid s (0,v) F ≤ mid s (0,v) H :=
    ⟨UniformCover.mono k s _ (fun X ↦ (ht.1 X).1),UniformCover.mono k s _ (fun X ↦ (ht.1 X).2)⟩
  exact difference (hm _) (hm _) ht.2

noncomputable def error := (slack + slack) + (slack + slack)

theorem decay : negligible (fun i ↦ ENNReal.ofReal (error i)) := by
  have hn := negligible_ofReal_add HighMasks.small HighMasks.small
  exact negligible_ofReal_add hn hn

theorem bounds (hk : 1 ≤ k) (T : Rows) (hf : Fits k T.card m d b r)
    (hl : (Fintype.card L : ℝ) = loan r) (a : Ks → L)
    (F : Ks → Raw) (G H : out T × L → Raw)
    (hg : ∀ l, short T (G l) m d b) (hh : ∀ l, short T (H l) m d b)
    (e : Ks → ℝ) (ht : ∀ s, Between k (F s) (G (chosen T a s)) (H (chosen T a s)) (e s))
    (V Z : phaseOf) :
    (𝔼 s, Δ s V Z (F s)) ≤ error k + 𝔼 s, e s := by
  refine (Finset.expect_le_expect fun s _ ↦ point k s V Z (ht s)).trans ?_
  simp only [Finset.expect_add_distrib]
  exact add_le_add (add_le_add
    (add_le_add (ideal k hk T hf hl a G hg V) (ideal k hk T hf hl a H hh V))
    (add_le_add (ideal k hk T hf hl a G hg Z) (ideal k hk T hf hl a H hh Z))) le_rfl

def Sandwich (T : Rows) (F : Raw) (m d b : ℕ) (e : ℝ) :=
  ∃ G H : Raw, short T G m d b ∧ short T H m d b ∧ Between k F G H e

theorem labeled (hk : 1 ≤ k) (T : Rows) (hf : Fits k T.card m d b r)
    (hl : (Fintype.card L : ℝ) = loan r) (a : Ks → L)
    (F : out T × L → Raw) (e : out T × L → ℝ)
    (ht : ∀ l, Sandwich k T (F l) m d b (e l))
    (V Z : phaseOf) :
    (𝔼 s, Δ s V Z (F (chosen T a s))) ≤ error k + 𝔼 s, e (chosen T a s) := by
  choose G H hg hh he using ht
  exact bounds k hk T hf hl a _ G H hg hh _ (fun s ↦ he _) V Z

end

/-! ## Using a uniform mean width in the fresh comparison -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "mid" => NativePublic.run (fresh k)
local notation "phaseOf" => Bits (dimension k) → Affine.Body k
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "Rows" => Finset (Fin (dimension k))
local notation "out" T:arg => NativeHints.Label k T
local notation "loan" r:arg => ((dimension k:ℝ)+1)^r
variable {m d b : ℕ}
local notation "Δ" s:arg V:arg Z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,V s) F - NativePublic.run (fresh k) s (0,Z s) F|

local notation "storeY" => StoredParity.Circuit.View k

variable {L : Type} [Fintype L]
variable {r : ℕ}

local notation "price" G:arg y:arg => ENNReal.toReal (Pr[= true | G y])
local notation "selView" T:arg D:arg y:arg =>
  NativeAux.combined k (InternalCounts.active k T) D y
local notation "code" C:arg s:arg => BinaryAux.code C s
local notation "samp" => InternalCounts.sample k

theorem direct (hk : 1 ≤ k) (T : Rows) (hf : Fits k T.card m d b 0) {D : offer} {e : ℝ}
    (ha : Sandwich k T (test D) m d b e) :
    advantage (native k) N (publicSamples k) (fresh k) D ≤ error k + e := by
  have hh (V Z : phaseOf) : (𝔼 s, Δ s V Z (test D)) ≤ error k + e := by
    have hl : (Fintype.card Unit : ℝ) = loan 0 := by simp
    simpa only [Finset.expect_const Finset.univ_nonempty] using
      labeled k hk T hf hl (fun _ ↦ ()) (fun _ ↦ test D) (fun _ ↦ e) (fun _ ↦ ha) V Z
  refine (NativeHints.actual_le k D).trans ?_
  have he (s : Ks) (v : Y) : NativeHints.observeBody k D s v = mid s (0,v) (test D) :=
    InsideRows.score_eq k s v D
  simp only [NativeHints.actualGap,NativeHints.observe_body,he]
  apply hh

def Given (T : Rows) (D : offer) (m d b : ℕ) (e : ℝ) (G : offer) :=
  ∀ y, Sandwich k T (test (selView T D y)) m d b (e + price G y)

theorem internal (hk : 1 ≤ k) (T : Rows) (hf : Fits k T.card m d b r)
    {D G : offer} {e : ℝ} (h : Given k T D m d b e G)
    (C : Fin r → Ks) (V : out T → BinaryAux.Image k r → storeY) :
    let y := fun s ↦ V (record k T s) (code C s)
    (𝔼 s, |score (samp s (NativeHints.upperPart k T s)) (selView T D (y s)) -
      score (samp s 0) (selView T D (y s))|) ≤ (error k + e) + 𝔼 s, price G (y s) := by
  intro y
  let w := fun l : out T × BinaryAux.Image k r ↦ V l.1 l.2
  have hl : (Fintype.card (BinaryAux.Image k r) : ℝ) = loan r := by simp [BinaryAux.Image]
  have ht := labeled k hk T hf hl (BinaryAux.code C)
    (fun l ↦ test (selView T D (w l))) (fun l ↦ e + price G (w l))
    (fun l ↦ h (w l)) (NativeHints.upperPart k T) (fun _ ↦ 0)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,← add_assoc] at ht
  simp only [InsideRows.score_eq]
  exact ht

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

local notation "runTest" i:arg D:arg => liftObserver (native i) (dimension i) (publicSamples i) D


theorem statistical (D : ∀ i, ViewObserver i) (e : ℕ → ℝ)
    (he : negligible (fun i ↦ ENNReal.ofReal (e i)))
    (ha : ∀ᶠ i in atTop, ∃ (T : Sets i) (m d b : ℕ), Fits i T.card m d b 0 ∧
      Sandwich i T (runTest i (D i)) m d b (e i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add decay he)
  filter_upwards [eventually_ge_atTop 1,ha] with i hi hh
  obtain ⟨T,m,d,b,hf,ht⟩ := hh
  exact ENNReal.ofReal_le_ofReal (direct i hi T hf ht)

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskBounds
