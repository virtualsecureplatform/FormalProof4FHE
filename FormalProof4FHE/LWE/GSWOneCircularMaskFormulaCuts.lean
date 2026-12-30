import FormalProof4FHE.LWE.GSWOneCircularResponseWaveComparison

/-! # Balanced cuts of mask formulas with bounded read multiplicity -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskFormula
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction Finset
open MaskWave WaveEnergy ResponseWave

/-! ## Occurrence counts in a mask formula -/

section

variable {n m w : ℕ}
local notation "Pos" => Fin m
local notation "Rows" => Finset (Fin n)

/-- Only mask wires are counted. All response bits will be available
to every gate, even inside subformulas. -/
abbrev Slot (n m w : ℕ) := Fin n × Fin m × Fin w

inductive Shape (n m w : ℕ) where
  | free
  | read (x : Slot n m w)
  | pair (left right : Shape n m w)
local notation "L" => Slot n m w
local notation "Tr" => Shape n m w

def weight : Tr → ℕ
  | .free => 0
  | .read _ => 1
  | .pair A B => weight A + weight B

def uses (x : L) : Tr → ℕ
  | .free => 0
  | .read y => if x = y then 1 else 0
  | .pair A B => uses x A + uses x B

def Reads (r : ℕ) (A : Tr) : Prop := ∀ x, uses x A ≤ r

theorem total (A : Tr) : (∑ x, uses x A) = weight A := by
  induction A with
  | free => simp [weight,uses]
  | read x => simp [weight,uses]
  | pair A B ha hb => simp only [uses,sum_add_distrib,ha,hb,weight]

theorem Reads.bound {r : ℕ} {A : Tr} (h : Reads r A) : weight A ≤ n * m * w * r := by
  rw [← total]
  refine (sum_le_card_nsmul univ _ r (fun x _ ↦ h x)).trans_eq ?_
  simp [Slot,mul_assoc]

def probe (j : Pos) (t : Fin w) (i : Fin n) : L := (i,j,t)

def untouched (A : Tr) (j : Pos) (t : Fin w) : Rows :=
  univ.filter fun i ↦ uses (probe j t i) A = 0

theorem available (A : Tr) (j : Pos) (t : Fin w) :
    n ≤ (untouched A j t).card + weight A := by
  have hu : (∑ i, uses (probe j t i) A) ≤ weight A := by
    rw [← total]
    refine le_trans (b := ∑ x ∈ univ.image (probe j t), uses x A) ?_
      (sum_le_sum_of_subset (subset_univ _))
    rw [sum_image (fun _ _ _ _ he ↦ congrArg Prod.fst he)]
  refine le_trans (b := (untouched A j t).card + ∑ i, uses (probe j t i) A)
    ?_ (Nat.add_le_add_left hu _)
  rw [untouched,card_filter,← sum_add_distrib]
  have h (i : Fin n) :
      1 ≤ (if uses (probe j t i) A = 0 then 1 else 0) + uses (probe j t i) A := by
    split <;> omega
  simpa using sum_le_sum (s := univ) (fun i _ ↦ h i)

end

/-! ## Splitting a formula by the number of mask reads -/

section

variable {n m w : ℕ}
local notation "L" => Slot n m w
local notation "Tr" => Shape n m w

/-- Cut out one subtree, leaving a slot for its output in the rest of the tree. -/
inductive Cut : Tr → Tr → Tr → Prop where
  | root (A : Tr) : Cut A A .free
  | left {A B C : Tr} (D : Tr) : Cut A B C → Cut (.pair A D) B (.pair C D)
  | right {A B C : Tr} (D : Tr) : Cut A B C → Cut (.pair D A) B (.pair D C)

theorem Cut.weight_add {A B C : Tr} (h : Cut A B C) : weight A = weight B + weight C := by
  induction h <;> simp only [weight] <;> omega

theorem Cut.uses_add {A B C : Tr} (h : Cut A B C) (x : L) :
    uses x A = uses x B + uses x C := by
  induction h <;> simp only [uses] <;> omega

theorem Cut.reads {A B C : Tr} (h : Cut A B C) {r : ℕ} (ha : Reads r A) :
    Reads r B ∧ Reads r C := by
  constructor <;> intro x <;> have := ha x <;> have := h.uses_add x <;> omega

theorem subtree (b : ℕ) (hb : 2 ≤ b) (A : Tr) (ha : b ≤ 3*weight A) :
    ∃ B C, Cut A B C ∧ b ≤ 3*weight B ∧ 3*weight B ≤ 2*b := by
  induction A with
  | free => simp only [weight] at ha; omega
  | read x =>
    exact ⟨_,_,Cut.root _,ha,by simp only [weight]; omega⟩
  | pair A D hA hD =>
    by_cases h : 3*weight (.pair A D) ≤ 2*b
    · exact ⟨_,_,Cut.root _,ha,h⟩
    simp only [weight] at h
    by_cases h' : b ≤ 3*weight A
    · obtain ⟨B,C,hc,hl,hu⟩ := hA h'
      exact ⟨_,_,hc.left D,hl,hu⟩
    obtain ⟨B,C,hc,hl,hu⟩ := hD (by omega)
    exact ⟨_,_,hc.right A,hl,hu⟩

theorem balanced (A : Tr) (ha : 2 ≤ weight A) :
    ∃ B C, Cut A B C ∧ 3*weight B ≤ 2*weight A ∧ 3*weight C ≤ 2*weight A := by
  obtain ⟨B,C,hc,hl,hu⟩ := subtree (weight A) ha A (by omega)
  exact ⟨_,_,hc,hu,by have := hc.weight_add; omega⟩

end

/-! ## Sharing the read budget on selected rows -/

section

variable {n m w : ℕ}
local notation "Pos" => Fin m
local notation "Rows" => Finset (Fin n)
local notation "Tr" => Shape n m w

def Limited (A : Tr) (j : Pos) (t : Fin w) (T : Rows) (r : ℕ) : Prop :=
  ∀ i ∈ T, uses (probe j t i) A ≤ r

theorem Limited.sub {A : Tr} {j : Pos} {t : Fin w} {T D : Rows} {r : ℕ}
    (h : Limited A j t T r) (hd : D ⊆ T) : Limited A j t D r :=
  fun i hi ↦ h i (hd hi)

/-- Retain a fraction of the rows on which the same two bounds
apply simultaneously. This accounts for multiple reads of a single bit. -/
theorem Cut.allocate {A B C : Tr} (hc : Cut A B C) {j : Pos} {t : Fin w}
    {T : Rows} {r : ℕ} (h : Limited A j t T r) :
    ∃ (D : Rows) (a b : ℕ), D ⊆ T ∧ T.card ≤ (r+1)*D.card ∧ a+b = r ∧
      Limited B j t D a ∧ Limited C j t D b := by
  let f (i : Fin n) := uses (probe j t i) B
  have hf (i : Fin n) (hi : i ∈ T) : f i ∈ range (r+1) := by
    rw [mem_range]
    have hh := h i hi
    rw [hc.uses_add] at hh
    unfold f
    omega
  let size := fun a ↦ (T.filter fun i ↦ f i = a).card
  obtain ⟨a,ha,hm⟩ := exists_max_image (range (r+1)) size (by simp)
  have hb : T.card ≤ (r+1)*size a := by
    have hs := sum_le_card_nsmul (range (r+1)) size (size a) hm
    unfold size at hs
    rwa [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hf,card_range,smul_eq_mul] at hs
  rw [mem_range] at ha
  refine ⟨T.filter fun i ↦ f i = a,a,r-a,filter_subset _ _,hb,by omega,?_,?_⟩
  · exact fun i hi ↦ le_of_eq (mem_filter.mp hi).2
  intro i hi
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  have hh := h i hi'
  unfold f at he
  rw [hc.uses_add,he] at hh
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskFormula
