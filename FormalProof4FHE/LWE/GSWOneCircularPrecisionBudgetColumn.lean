import FormalProof4FHE.LWE.GSWOneCircularMaskPrecisionTop
import FormalProof4FHE.LWE.GSWOneCircularNativeWordFamily

/-! # Read bits of individual mask columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativePublic (run bump)
open NativeHalf (after applyStep)
open NativeBias (uniform_average iid_average)

open NativeHalf (loss applyTop clean whole equivariant even_of_width rotate low val_rotate)
open MaskPrecision (Blind half_shift)
open NativeParity (offset offset_run sum_body shift_diff bound)
open NativePublic (front)

/-! ## Counting bits of a single mask column through rotations -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "Pos" => Fin m
local notation "Body" => Fin m → ZMod q
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable {b k l t : ℕ}
local notation "BitsRead" => Finset (Fin w × Fin n)

theorem rotate_position (hq : q = 2^w) (hw : 0 < w) (i : Fin w) :
    ∃ l : Fin w, ∀ x : Q, (rotate x).val.testBit i.val = x.val.testBit l.val := by
  obtain ⟨he,ht⟩ := even_of_width hq hw
  have hv (x : Q) : x.val / 2 < 2^(w-1) := by
    have := x.val_lt
    omega
  by_cases hi : i.val < w-1
  · have hx : i.val+1 < w := by omega
    refine ⟨⟨i.val+1,hx⟩,?_⟩
    intro x
    simp only [val_rotate he,ht,add_comm (x.val/2),Nat.testBit_two_pow_mul_add _ (hv x),hi,ite_true,
      Nat.testBit_div_two]
  refine ⟨⟨0,hw⟩,?_⟩
  intro x
  have h₁ : (low x).testBit 0 = x.val.testBit 0 := by
    simp [low,Nat.testBit_zero]
  simp only [val_rotate he,ht,add_comm (x.val/2),Nat.testBit_two_pow_mul_add _ (hv x),ite_eq_right hi,
    show i.val-(w-1) = 0 by omega,h₁]

/-- The observer may use all responses and all other mask columns.
At j it only needs the indicated word bits. -/
def Uses (j : Pos) (V : BitsRead) (F : Test) : Prop :=
  ∀ X Y, X.2 = Y.2 →
    (∀ i c, c ≠ j → X.1 i c = Y.1 i c) →
    (∀ a i, (a,i) ∈ V → (X.1 i j).val.testBit a.val = (Y.1 i j).val.testBit a.val) →
    F X = F Y

def Thin (w b : ℕ) (j : Pos) (F : Test) : Prop := ∃ V : Finset (Fin w × Fin n),
  V.card < b ∧ Uses j V F

theorem Uses.hidden (hq : q = 2^w) {j : Pos} {V : BitsRead} {F : Test}
    (h : Uses j V F) (a : Fin w) (r : Fin n) (hr : (a,r) ∉ V) :
    Blind j a.val r F := by
  intro A y
  refine h _ _ rfl (fun i c hc ↦ MaskPrecision.elsewhere _ _ _ _ (by simp [hc])) ?_
  intro l i hi
  change (MaskPrecision.changeRows j a.val {r} A i j).val.testBit _ = _
  by_cases hx : i = r
  · subst i
    have hh : a.val ≠ l.val := by
      intro he
      exact hr ((Fin.ext he).symm ▸ hi)
    rw [MaskPrecision.at_row j _ _ A r (by simp),MaskPrecision.flip_bit hq a.isLt]
    simp [hh]
  rw [MaskPrecision.elsewhere _ _ _ _ (by simp [hx])]

omit [NeZero q] in
theorem Thin.shift {j : Pos} {F : Test} (h : Thin w b j F) (v : Body) :
    Thin w b j (NativePublic.shift (0,v) F) := by
  obtain ⟨V,hv,hu⟩ := h
  refine ⟨V,hv,?_⟩
  intro X Y hy hc hr
  exact hu _ _ (by simp [hy]) (by simpa using hc) (by simpa using hr)

omit [NeZero q] in
theorem Thin.after {j : Pos} {F : Test} (h : Thin w b j F) (z : Q) :
    Thin w b j (after F j z) := h.shift _

theorem Thin.step (hq : q = 2^w) (hw : 0 < w) {j : Pos} {F : Test} (h : Thin w b j F)
    (R : ℕ) : Thin w b j (applyStep R j F) := by
  obtain ⟨V,hv,hu⟩ := h
  choose f hf using rotate_position hq hw
  refine ⟨V.image (fun p ↦ (f p.1,p.2)),lt_of_le_of_lt Finset.card_image_le hv,?_⟩
  intro X Y hy hc hr
  simp only [applyStep]
  refine congrArg (Bind.bind _) (funext fun u ↦ congrArg (Bind.bind _) (funext fun v ↦ ?_))
  refine hu _ _ (by simp only [NativeHalf.halve,hy]) ?_ ?_
  · intro i c h'
    simp only [NativeHalf.halve,NativeHalf.roll_ne j _ h',hc i c h']
  intro a i ha
  simp only [NativeHalf.halve,NativeHalf.roll_at,hf]
  exact hr _ _ (Finset.mem_image.mpr ⟨(a,i),ha,rfl⟩)

end

/-! ## A lightly read bit position near the top -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Rows" => Finset (Fin n)
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "hiBit" => ((q / 2 : ℕ) : ZMod q)

variable {b k l t : ℕ}
local notation "BitsRead" => Finset (Fin w × Fin n)

open NativeWord (ones)

def readRows (V : BitsRead) (a : Fin w) : Rows := Finset.univ.filter fun i ↦ (a,i) ∈ V

theorem sum_rows (V : BitsRead) : ∑ a, (readRows V a).card = V.card := by
  have he (a : Fin w) : (readRows V a).card = (V.filter (fun p ↦ p.1 = a)).card := by
    refine Finset.card_bij (fun i _ ↦ (a,i)) ?_ ?_ ?_
    · simp [readRows]
    · simp
    · rintro ⟨l,i⟩ h
      simp [readRows] at h ⊢
      grind
  simp only [he]
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using
    (Finset.sum_fiberwise V Prod.fst (fun _ ↦ (1:ℕ)))

theorem position (V : BitsRead) (hl : l < w) (hv : V.card < (l+1)*b) :
    ∃ a : Fin w, w-1-a.val ≤ l ∧ (readRows V a).card < b := by
  let I : Finset (Fin w) := Finset.univ.filter fun a ↦ w-1-a.val ≤ l
  have hi : l+1 ≤ I.card := by
    rw [← Fintype.card_fin (l+1),← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (fun r ↦ (⟨w-1-r.val,by omega⟩ : Fin w))
      (by intro r _; simp [I]; omega) (by intro r _ u _ h; simp at h; omega)
  by_contra! h
  refine hv.not_ge ((Nat.mul_le_mul_right b hi).trans ?_)
  calc
    I.card*b = ∑ _ ∈ I, b := by simp
    _ ≤ ∑ a ∈ I, (readRows V a).card :=
      Finset.sum_le_sum fun a ha ↦ h a (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a, (readRows V a).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
    _ = _ := sum_rows _

def needed (k l b : ℕ) := b + k*(4*(2^l)^2)

theorem compare (hq : q = 2^w) (hl : l < w) (j : Pos) (s : K) (F : Test)
    (hs : needed k l b ≤ (ones s).card) (hf : Thin w ((l+1)*b) j F) (χ : ProbComp Q) :
    |run χ s 0 F - run χ s 0 (after F j hiBit)| ≤ (1/2:ℝ)^k := by
  obtain ⟨V,hv,hu⟩ := hf
  obtain ⟨a,ha,hr⟩ := position V hl hv
  obtain ⟨he,ht⟩ := even_of_width hq (by omega)
  let r := w-1-a.val
  have heq : ((2^r:ℕ):Q)*2^a.val = hiBit := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add,ht,Nat.cast_pow,Nat.cast_ofNat,
      show r+a.val = w-1 by unfold r; omega]
  refine half_shift hq he a.isLt (by positivity) heq j s F χ (ones s \ readRows V a) ?_ ?_
  · have h₁ := Finset.le_card_sdiff (t := ones s) (s := readRows V a)
    have h₂ : k * (4*(2^r)^2) ≤ k * (4*(2^l)^2) := by gcongr
    unfold needed at hs
    omega
  intro i hi
  obtain ⟨hi,hx⟩ := Finset.mem_sdiff.mp hi
  exact ⟨(Finset.mem_filter.mp hi).2,hu.hidden hq a i (by simpa [readRows] using hx)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionBudget
