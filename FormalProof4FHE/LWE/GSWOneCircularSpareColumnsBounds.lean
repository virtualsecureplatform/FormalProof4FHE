import FormalProof4FHE.LWE.GSWOneCircularFreeColumnsTransfer

/-! # Separating records by their fully accessible columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SpareColumns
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

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

open SelectedOrbit (second rotate)
open NativeOrbit (Views key)
open NativePublic (bump)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (complement)
open NativeConditional (Secure)

open GSWBinaryRandomization (transformTranscript)
open SparseFlip (randomize)
open ShortOrbit (read invert pair delta change)
open StoredParity.Circuit.Correction.Worst (loss)

open NativePublic (rowMask run pass miss offset)
open NativeShift (shifted)
open NativeMeasure (centered)

open ErasedRows (Off adv)
open IntervalBits (Covered Idle Active digit unitAt)
open NativeHints (penalty)
open FormalProof4FHE.BlockBinary

open Sketch.Rectangle (mix partialScore rawResponse)
open NativeParity (offset_run)

open UniformCover (Free)
open Internal.Shuffle (small_card)
open FreeColumns (Flat fee)

/-! ## Records specifying unrestricted columns and unused bits -/

section

abbrev Limited (n d : ℕ) := ↥(Internal.Shuffle.small n d)

theorem size {n d : ℕ} (A : Limited n d) : A.val.card ≤ d :=
  (Finset.mem_filter.mp A.property).2

theorem choices (n d : ℕ) : Fintype.card (Limited n d) ≤ (n+1)^d := by
  unfold Limited
  rw [Fintype.card_coe]
  exact small_card _ _

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "VFun" => HelperEntropy.Observation k → ℝ
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "μ" => IntervalBits.mass k
local notation "Step" => (2 : ZMod (modulus k)) ^ cutoff k

local notation "CP" => Fin (count k) × Fin (width k)

local notation "SetC" => Finset (Fin (count k))

local notation "sets" d:arg => Limited (count k) d
local notation "pool" h:arg => Option (Limited (dimension k) h)
variable {J : Type} {d h : ℕ}

/-- A record specifies a set of full columns and an optional set of
mask rows at each bit. The empty set of rows is allowed. -/
structure Plan (J : Type) (d h : ℕ) where
  read : (Obs) → J
  full : J → sets d
  spare : J → (CP) → pool h

variable (A : Plan k J d h)

def Valid (F : Raw) :=
  ∀ j (p : CP), p.1 ∉ (A.full j).val → cutoff k ≤ p.2.val →
    match A.spare j p with
    | none => Free k F A.read j p none
    | some U => ∀ i ∈ U.val, Free k F A.read j p (some i)

def Missed (s : Ks) : pool h → Prop
  | none => False
  | some U => Off k U.val s

def Good (s : Ks) (j : J) := ∀ p, ¬ Missed k s (A.spare j p)

theorem free (F : Raw) (ha : Valid k A F) (s : Ks) (j : J) (hj : Good k A s j)
    (p : CP) (hp : p.1 ∉ (A.full j).val) (hb : cutoff k ≤ p.2.val) :
    ∃ r, Active k s r ∧ Free k F A.read j p r := by
  have ht := ha j p hp hb
  have he := hj p
  cases hw : A.spare j p with
  | none =>
    rw [hw] at ht
    exact ⟨none,trivial,ht⟩
  | some U =>
    rw [hw] at ht he
    change ¬ Off k U.val s at he
    unfold Off at he
    push Not at he
    obtain ⟨i,hi,hs⟩ := he
    exact ⟨some i,by simpa [Active] using hs,ht i hi⟩

theorem flat_of_idle (s : Ks) (F : VFun) (I : SetC)
    (hf : ∀ c ∉ I, Covered k F s c (cutoff k)) : Flat k I s F := by
  intro u hu v
  have he (T : SetC) :
      μ F s (v + ∑ c ∈ T, Pi.single c (Step * u c)) = μ F s v := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert c T hc ih =>
      rw [Finset.sum_insert hc,add_comm (Pi.single _ _),← add_assoc]
      by_cases h : c ∈ I
      · simpa only [hu c h,mul_zero,Pi.single_zero,add_zero] using ih
      exact (UniformCover.multiple k s F c (hf c h) (u c) _).trans ih
  have hh : (∑ c, Pi.single c (Step * u c)) = Step • u := by
    funext c
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hh,he]

end

end

/-! ## Lower bounds grouped by the fully read columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept

local notation "inc" => IntervalBits.bump k

local notation "sets" d:arg => Limited (count k) d
variable {J : Type} {d h : ℕ}

variable (A : Plan k J d h)

noncomputable def piece (F : Raw) (I : sets d) : Raw := fun X ↦
  if A.full (A.read X) = I then F X else pure false

noncomputable def keep (F : Raw) (I : sets d) (s : Ks) : Raw := fun X ↦
  if Good k A s (A.read X) then piece k A F I X else pure false

theorem piece_eq (F : Raw) (I : sets d) (X : Obs) :
    ac (piece k A F I) X = if A.full (A.read X) = I then ac F X else 0 := by
  by_cases h : A.full (A.read X) = I <;> simp [h,piece,NativeParity.accept]

theorem keep_eq (F : Raw) (I : sets d) (s : Ks) (X : Obs) :
    ac (keep k A F I s) X = if Good k A s (A.read X) then ac (piece k A F I) X else 0 := by
  by_cases h : Good k A s (A.read X) <;> simp [h,keep,NativeParity.accept]

theorem pieces (F : Raw) (X : Obs) : ac F X = ∑ I, ac (piece k A F I) X := by
  simp [piece_eq]

theorem disjoint (F : Raw) (s : Ks) (X : Obs) : (∑ I, ac (keep k A F I s) X) ≤ ac F X := by
  by_cases h : Good k A s (A.read X)
  · simp only [keep_eq,h,ite_true,← pieces,le_refl]
  simp only [keep_eq,h,ite_false,Finset.sum_const_zero]
  exact ENNReal.toReal_nonneg

theorem one (F : Raw) (ha : Valid k A F) (I : sets d) (s : Ks) (j : J) :
    Flat k I.val s (fun X ↦ if A.read X = j then ac (keep k A F I s) X else 0) := by
  apply flat_of_idle
  intro c hc b hb hw
  by_cases hj : Good k A s j ∧ A.full j = I
  · obtain ⟨r,hr,hf⟩ := free k A F ha s j hj.1 (c,⟨b,hw⟩) (by simpa only [hj.2] using hc) hb
    refine ⟨r,hr,?_⟩
    intro X hx
    by_cases hm : A.read X = j ∨ A.read (X + inc r c b) = j
    · obtain ⟨he,hg⟩ := hf X hx hm
      simp only [keep_eq,piece_eq,he,hg]
    simp [(not_or.mp hm).1,(not_or.mp hm).2]
  have he (X : Obs) : (if A.read X = j then ac (keep k A F I s) X else 0) = 0 := by
    by_cases hx : A.read X = j
    · rw [ite_eq_left hx,keep_eq,piece_eq,hx]
      split
      · rw [ite_eq_right (fun h ↦ hj ⟨‹_›,h⟩)]
      rfl
    exact ite_eq_right hx
  exact ⟨none,trivial,fun _ _ ↦ by simp only [he]⟩

theorem flat [Fintype J] (F : Raw) (ha : Valid k A F) (I : sets d) (s : Ks) :
    Flat k I.val s (ac (keep k A F I s)) := by
  let g (j : J) (X : Obs) := if A.read X = j then ac (keep k A F I s) X else 0
  have he : ac (keep k A F I s) = fun X ↦ ∑ j, g j X := by
    funext X
    simp [g]
  rw [he]
  intro u hu v
  simp only [IntervalBits.mass,Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ one k A F ha I s j u hu v

end

end FormalProof4FHE.LWE.GSWOneCircular.SpareColumns
