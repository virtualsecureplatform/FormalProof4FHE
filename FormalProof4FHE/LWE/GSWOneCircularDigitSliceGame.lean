import FormalProof4FHE.LWE.GSWOneCircularDigitSliceIdentity

/-! # Security from a digitwise bound on the internal product columns -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitSlice
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open NativeHints (address response)
open NativeInterior (outside)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalBits (frame mass translate out)
open NativeDiagonal (parseval)
open NativeMeasure (countAt parity)

/-! ## Comparison on an entire internal product block -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

variable (T : Finset (Fin (dimension k)))
local notation "Charges" => Fin (count k) → ℕ → Bits (dimension k) → ℝ
local notation "inc" s:arg => offset s (NativePatch.patch k T (binaryEmbed s))
open NativeHints (address_pair address_public address_body)
open NativeInterior (outside_offset)
open IntervalDepth (law observe compare_key)
open IntervalBits (Live)

def Relevant (c : Col) (l : ℕ) :=
  ∃ i j d, address k c = some (i,j,d) ∧ i ∈ T ∧ j ∈ T ∧ i ≠ j ∧ d.val ≤ l

/-- A product column incurs a digit cost only at secrets for which the
product changes the phase. -/
def Needed (s : Ks) (c : Col) (l : ℕ) :=
  ∃ i j d, address k c = some (i,j,d) ∧ Live k T s i j ∧ d.val ≤ l

theorem needed_relevant {s : Ks} {c : Col} {l : ℕ} (h : Needed k T s c l) :
    Relevant k T c l := by
  obtain ⟨i,j,d,ha,hl,hd⟩ := h
  exact ⟨i,j,d,ha,hl.1,hl.2.1,hl.2.2.1,hd⟩

def Covers (F : Fun) (b : Charges) :=
  ∀ c l, l < W → ∀ s, 0 ≤ b c l s ∧
    (Needed k T s c l → ∀ v, |coefficient k F s c l v| ≤ b c l s)

noncomputable def bill (b : Charges) (s : Ks) (c : Col) :=
  2 * ∑ l ∈ Finset.range W, b c l s

theorem all_high (s : Ks) (c : Col) : (inc s) c = IntervalBits.high k T W s c := by
  apply NativePad.columns k (P := fun a ↦ (inc s) a = IntervalBits.high k T W s a) _ _ c
  · intro i
    simp [NativePatch.patch_offset,NativePatch.public_slot,IntervalBits.high,address_public]
  intro i u d
  cases u using Fin.cases with
  | zero =>
    erw [NativePatch.patch_offset,NativePatch.body_slot,IntervalBits.high,address_body]
    simp
  | succ j =>
    erw [IntervalBits.at_product,IntervalBits.high,address_pair]
    simp

theorem one (F : Fun) (b : Charges) (hb : Covers k T F b)
    (s : Ks) (v : Body) (c : Col) :
    |mass k F s (v + Pi.single c ((inc s) c)) - mass k F s v| ≤ bill k b s c := by
  have hp (a : Col) : 0 ≤ bill k b s a := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun l hl ↦ (hb a l (Finset.mem_range.mp hl) s).1)
  rw [all_high k T s c,IntervalBits.high,Nat.sub_self]
  cases h : address k c with
  | none => simpa using hp c
  | some a =>
    obtain ⟨i,j,d⟩ := a
    by_cases hs : Live k T s i j
    · simp only [ite_eq_left (And.intro hs (Nat.zero_le d.val))]
      rw [← mul_neg_one]
      refine (column k F s v c (-1) (d.isLt.le : d.val ≤ W)
        (fun l ↦ b c l s) ?_).trans ?_
      · intro l hl
        obtain ⟨hd,hw⟩ := Finset.mem_Ico.mp hl
        exact (hb c l hw s).2 ⟨i,j,d,h,hs,hd⟩
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ he ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp he).2)
          (fun l hl _ ↦ (hb c l (Finset.mem_range.mp hl) s).1)
    simpa [hs] using hp c

theorem accumulate (F : Fun) (b : Charges) (hb : Covers k T F b)
    (s : Ks) (v : Body) (C : Finset (Col)) :
    |mass k F s (v + ∑ c ∈ C, Pi.single c ((inc s) c)) - mass k F s v| ≤
      ∑ c ∈ C, bill k b s c := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a C ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,add_comm (Pi.single _ _),← add_assoc]
    exact (abs_sub_le _ _ _).trans (add_le_add (one k T F b hb s _ a) ih)

theorem batch (F : Fun) (b : Charges) (hb : Covers k T F b) (s : Ks) (v : Body) :
    |mass k F s (v + inc s) - mass k F s v| ≤ ∑ c, bill k b s c := by
  have he : (∑ c, Pi.single c ((inc s) c)) = inc s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he]
  exact accumulate k T F b hb s v _

end

/-! ## A finite security bound with the original key and noise -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "S" => StoredParity.Circuit.wires k

variable (T : Finset (Fin (dimension k)))
local notation "Charges" => Fin (count k) → ℕ → Bits (dimension k) → ℝ
local notation "inc" s:arg => offset s (NativePatch.patch k T (binaryEmbed s))
open NativeHints (address_pair address_public address_body)
open NativeInterior (outside_offset)
open IntervalDepth (law observe compare_key)
open IntervalBits (Live)

theorem expect_bound {A : Type} [Fintype A] (ν : ProbComp A)
    (F G : A → ℝ) {a : ℝ} (h : ∀ x, |F x - G x| ≤ a) :
    |expectation ν F - expectation ν G| ≤ a := by
  rw [← SquaredBias.expectation_sub]
  refine le_trans ?_ (expectation_const ν a).le
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

theorem fixed_secret (χ : ProbComp R) (f : ViewObserver k) (b : Charges)
    (hb : Covers k T (out k f) b) (s : Ks) :
    |law k χ mark s f - law k χ (outside k (fun _ ↦ T)) s f| ≤ ∑ c, bill k b s c := by
  rw [law,law,offset_run,offset_run χ s (outside k (fun _ ↦ T) s),outside_offset k (fun _ ↦ T) s]
  let v := offset s (outside k (fun _ ↦ T) s)
  change |observe k χ f s (v + inc s) - observe k χ f s v| ≤ _
  rw [IntervalDepth.response_eq,IntervalDepth.response_eq]
  apply expect_bound
  intro e
  simp only [add_assoc,add_comm (inc s) e]
  simp only [← add_assoc v e (inc s)]
  exact batch k T _ b hb s (v+e)

theorem finite (χ : ProbComp R) (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (ht : d ≤ T.card)
    (b : Charges) (hb : Covers k T (out k f) b) :
    advantage g N pub χ f ≤ (𝔼 s, ∑ c, bill k b s c) + δ + δ := by
  have hu := compare_key k χ P hp hδ f hf (fun _ ↦ T) (fun _ _ _ ↦ rfl)
  have hz : NativeBlock.shortfall k d T = 0 := ite_eq_right (not_lt.mpr ht)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hu
  refine hu.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  exact Finset.expect_le_expect fun s _ ↦ fixed_secret k T χ f b hb s

def Budget (F : Fun) (ε : ℝ) :=
  ∀ c l, l < W → Relevant k T c l →
    ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ ε ∧ ∀ s v, |coefficient k F s c l v| ≤ a s

def ActiveBudget (F : Fun) (ε : ℝ) :=
  ∀ c l, l < W → Relevant k T c l →
    ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ ε ∧ ∀ s, 0 ≤ a s ∧
      (Needed k T s c l → ∀ v, |coefficient k F s c l v| ≤ a s)

theorem collect_active (F : Fun) {ε : ℝ} (he : 0 ≤ ε) (h : ActiveBudget k T F ε) :
    ∃ b, Covers k T F b ∧ (𝔼 s, ∑ c, bill k b s c) ≤
      (count k:ℝ) * (2 * ((W:ℝ)*ε)) := by
  have hh : ∀ c l, ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ ε ∧ ∀ s, 0 ≤ a s ∧
      (l < W → Needed k T s c l → ∀ v, |coefficient k F s c l v| ≤ a s) := by
    intro c l
    by_cases hu : l < W ∧ Relevant k T c l
    · obtain ⟨a,ha,hx⟩ := h c l hu.1 hu.2
      exact ⟨a,ha,fun s ↦ ⟨(hx s).1,fun _ ↦ (hx s).2⟩⟩
    exact ⟨fun _ ↦ 0,by simpa using he,fun _ ↦
      ⟨le_rfl,fun hl hr ↦ (hu ⟨hl,needed_relevant k T hr⟩).elim⟩⟩
  choose b hb ht using hh
  refine ⟨b,fun c l hl s ↦ ⟨(ht c l s).1,(ht c l s).2 hl⟩,?_⟩
  rw [Finset.expect_sum_comm]
  have hcell (c : Col) : (𝔼 s, bill k b s c) ≤ 2 * ((W:ℝ)*ε) := by
    unfold bill
    rw [← Finset.mul_expect,Finset.expect_sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range W) (fun l _ ↦ hb c l)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ hcell c)

theorem collect (F : Fun) {ε : ℝ} (he : 0 ≤ ε) (h : Budget k T F ε) :
    ∃ b, Covers k T F b ∧ (𝔼 s, ∑ c, bill k b s c) ≤
      (count k:ℝ) * (2 * ((W:ℝ)*ε)) := by
  apply collect_active k T F he
  intro c l hl hr
  obtain ⟨a,ha,hx⟩ := h c l hl hr
  exact ⟨a,ha,fun s ↦ ⟨(abs_nonneg _).trans (hx s 0),fun _ ↦ hx s⟩⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitSlice
