import FormalProof4FHE.LWE.GSWOneCircularExtraPrivacyParameters

/-! # One exact inner product beside all original columns and their tags -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExtraPrivacy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open TableParity (Tags)

open SampleHash (coefficients body Short)
open ExtraSample (inputs)

open ExtraCircuit (deviation joint)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Counting the possible tag sums of binary coefficients -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)

theorem binary (Z : Tag) (z : R) (hz : ∀ s i, Z s i = 0 ∨ Z s i = z) :
    Short Z 1 (n+1) := by
  intro x
  refine ⟨fun j ↦ z * j.val,fun s ↦ ?_⟩
  have hc (i : Fin n) : ∃ a : ℕ, a ≤ 1 ∧ Z s i * coefficients x i = z * (a:R) := by
    rcases hz s i with e|e
    · exact ⟨0,Nat.zero_le _,by simp [e]⟩
    exact ⟨(x i).val,by have := (x i).isLt; omega,by simp only [e,coefficients]⟩
  choose a ha he using hc
  have hn : (∑ i, a i) ≤ n := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ha i)
  refine ⟨⟨_,Nat.lt_succ_of_le hn⟩,?_⟩
  simp only [body,dotProduct,he,Nat.cast_sum,Finset.mul_sum]

end

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "sig" i:arg => inputs (FreeSet.index i) (aux i) (Nat.choose (aux i) 2)
local notation "Joint" i:arg => (Table i × Table i) → ProbComp Bool
local notation "prodTags" => IntervalOrdinary.correction
local notation "num" i:arg => Nat.choose (aux i) 2 + 1

def Few (Z : Tags) := ∀ i, Short (Z i) 1 (num i)

theorem zero : Few 0 := fun _ ↦ binary _ 0 (fun _ _ ↦ Or.inl rfl)

theorem quadratic : Few prodTags := by
  intro i
  refine binary _ (-ResponsePad.height i) (fun s l ↦ ?_)
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers l
  cases hx : s x <;> cases hy : s y <;>
    simp [IntervalOrdinary.entry,ResponsePad.height,binaryEmbed,hx,hy]

def Strong (Z : Tags) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (c : Cols i) (D : Joint i),
      Mixture (sig i) D (P.eval i) →
        deviation (χ i) (Z i) c D ≤ δ i ∧ joint (χ i) (Z i) c D ≤ δ i

theorem safe {Z : Tags} (hz : Few Z) (hp : TableParity.Private Z) : Strong Z := by
  intro P
  obtain ⟨ε,he,hm⟩ := TableMoment.robust hp (gates P)
  refine ⟨_,small_total he (fun i ↦ (hm i).1),?_⟩
  filter_upwards [room,enough] with i hw hr
  refine ⟨positive i _,fun c D hf ↦ ?_⟩
  have h := (hm i).2
  refine ⟨(ExtraCircuit.bound _ _ c (hz i) hw hr (covers i) SampleHash.narrow_errors
    (cost_bound P i) h D hf).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  exact ExtraCircuit.entire _ _ c (hz i) hw hr (covers i) SampleHash.narrow_errors
    (cost_bound P i) h D hf

theorem challenge {Z : Tags} (hp : Strong Z) : ExtraSample.Private Z := by
  intro P
  obtain ⟨δ,hd,ht⟩ := hp P
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht] with i hi
  exact ⟨hi.1,fun c _ D hf ↦ (ExtraCircuit.control _ _ c D).trans (hi.2 c D hf).1⟩

theorem ordinary (hl : regular) : Strong 0 := safe zero (TableParity.ordinary hl)

theorem one (hl : regular) : ExtraSample.Private 0 := challenge (ordinary hl)

theorem triangle_iff (hl : regular) :
    IntervalTriangle.Private ↔ ExtraSample.Private prodTags :=
  ⟨fun h ↦ challenge (safe quadratic h), ExtraSample.triangle hl⟩

end

/-! ## The converse by ignoring the independent pair -/

section
variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)

def ignore (F : Test) : Joint := fun X ↦ F X.1

theorem same (χ : ProbComp R) (Z : Tag) (c : Fin n) (F : Test) :
    joint χ Z c (ignore F) = TableMoment.mean χ Z F := by
  have he : ∀ a y, ExtraCircuit.read c (ignore F) a y = F := fun _ _ ↦ rfl
  simp only [joint,ExtraCircuit.reference,ExtraCircuit.known,he,
    Finset.expect_const Finset.univ_nonempty,TableMoment.mean]

theorem lift {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture (inputs k d n) (ignore F) a := by
  have hg := NativeCoupled.compose _ (bundle ExtraSample.left) hf
  simp only [mul_zero,zero_add] at hg
  exact hg

end

section
local notation "w" i:arg => width (FreeSet.index i)
local notation "d" i:arg => aux i
local notation "n" i:arg => Nat.choose (aux i) 2
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "prodTags" => IntervalOrdinary.correction

theorem forget {Z : Tags} (hs : Strong Z) : TableParity.Private Z := by
  apply TableMoment.forget
  intro P F hf
  obtain ⟨δ,hd,ht⟩ := hs P
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [ht,room] with i hi hw
  have hn : 0 < n i := lt_of_lt_of_le (by omega : 0 < d i + 1 + w i) hw.2.1
  let c : Cols i := ⟨0,hn⟩
  have he := (hi.2 c _ (lift (hf i))).2
  rw [same] at he
  exact ENNReal.ofReal_le_ofReal he

theorem strong_iff {Z : Tags} (hz : Few Z) : TableParity.Private Z ↔ Strong Z :=
  ⟨safe hz,forget⟩

theorem triangle : IntervalTriangle.Private ↔ Strong prodTags := strong_iff quadratic

theorem full (hl : regular) (hp : Strong prodTags) : Full :=
  ExtraSample.sufficient hl (challenge hp)

end

end FormalProof4FHE.LWE.GSWOneCircular.ExtraPrivacy
