module
public import FormalProof4FHE.TFHE.PBSProfileSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
  [Fintype Y]

def tally (m : Step → Y → ℝ) : List Step → Y → ℝ
  | [], _ => 0
  | j::L, y => m j y + tally m L y

def portion (B : Y → Prop) (m : Y → ℝ) :=
  ∑ y, if B y then m y else 0

def hits (μ : Measure Ω) (P : Step → Ω → Prop) (f : Step → Ω → Y)
    (j : Step) := Transport.mass μ (P j) (f j)

def allHits (μ : Measure Ω) (g : Step → Ω → Y) (j : Step) (y : Y) :=
  μ.real {w | g j w = y}

omit [Fintype Y] in
theorem tally_nonneg (m : Step → Y → ℝ) (h : ∀ j y, 0 ≤ m j y)
    (L : List Step) (y : Y) : 0 ≤ tally m L y := by
  induction L with
  | nil => exact le_rfl
  | cons j L ih => exact add_nonneg (h j y) ih

theorem split (B : Y → Prop) (m : Step → Y → ℝ) (j : Step) (L : List Step) :
    portion B (tally m (j::L)) = portion B (m j) + portion B (tally m L) := by
  rw [portion,portion,portion,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : B y <;> simp only [tally,h,ite_true,ite_false,zero_add]

theorem exactly (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω → Prop)
    (f : Ω → Y) (B : Y → Prop) :
    μ.real {x | p x ∧ B (f x)} = portion B (Transport.mass μ p f) := by
  rw [Transport.partition μ (fun x => p x ∧ B (f x)) f,portion]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : B y
  · rw [ite_eq_left h,Transport.mass,Transport.mass]
    apply congrArg μ.real
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,hx.2.symm ▸ h⟩,hx.2⟩⟩
  have he : {x | (p x ∧ B (f x)) ∧ f x = y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hx => h (hx.2 ▸ hx.1.2)
  rw [ite_eq_right h,Transport.mass,he,measureReal_empty]

theorem covered (μ : Measure Ω) [IsFiniteMeasure μ] (L : List Step)
    (P : Step → Ω → Prop) (f : Step → Ω → Y) (B : Y → Prop) :
    μ.real (Set.ofPred (seen L P f B)) ≤ portion B (tally (hits μ P f) L) := by
  induction L with
  | nil =>
    have he : Set.ofPred (seen [] P f B) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_,h,_⟩ => by simp at h
    simp [he,portion,tally]
  | cons j L ih =>
    rw [split,hits,← exactly]
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ih))
    rintro x ⟨i,hi,hx⟩
    rcases List.mem_cons.mp hi with rfl|ha
    · exact Or.inl hx
    exact Or.inr ⟨i,ha,hx⟩
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
