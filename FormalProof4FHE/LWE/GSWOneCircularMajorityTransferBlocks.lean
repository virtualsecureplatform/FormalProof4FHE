import FormalProof4FHE.LWE.GSWOneCircularMajorityAgreementCorrelation
import FormalProof4FHE.LWE.GSWOneCircularPhasePackingChoice

/-! # Separating products of complex factors and signed majorities -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MajorityTransfer
open Finset

open MajorityBasis (maj Degree input bits)
open MajorityAgreement (sign parity)

/-! ## Two groups of odd blocks with a common polynomial degree bound -/

section

abbrev Cube (m t : ℕ) := Fin t → Finset (Fin (2*m+1))

section
variable {m t r d : ℕ}
local notation "K" => ZMod 2
local notation "Block" => Finset (Fin (2*m+1))
local notation "I" => Fin t
local notation "Point" => Cube m t
local notation "Space" => Cube m t × Cube m r

def both (m t r : ℕ) : Set (Cube m t × Cube m r → K) :=
  {f | (∃ i j, f = fun w ↦ input i j w.1) ∨ (∃ i j, f = fun w ↦ input i j w.2)}

def prepend (z : Block) (X : Point) : Cube m (t+1) := Fin.cons z X

theorem head (z : Block) (X : Point) : prepend z X 0 = z := Fin.cons_zero _ _

theorem tail (z : Block) (X : Point) (i : I) :
    prepend z X i.succ = X i := Fin.cons_succ _ _ _

def freeze (z : Block) (w : Space) := (prepend z w.1, w.2)

def move (w : Cube m t × Cube m (r+1)) : Cube m (t+1) × Cube m r :=
  (prepend (w.2 0) w.1,fun i ↦ w.2 i.succ)

theorem freeze_degree {f : Cube m (t+1) × Cube m r → K} (h : Degree (both m (t+1) r) d f)
    (z : Block) : Degree (both m t r) d (fun w ↦ f (freeze z w)) := by
  refine MajorityBasis.subst h (freeze z) ?_
  rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
  · cases i using Fin.cases with
    | zero => exact .const _ (MajorityBasis.bit j z)
    | succ i =>
      refine .var (.inl ⟨i,j,?_⟩)
      funext w
      simp only [freeze,MajorityBasis.input,tail]
  exact .var (.inr ⟨i,j,rfl⟩)

theorem move_degree {f : Cube m (t+1) × Cube m r → K} (h : Degree (both m (t+1) r) d f) :
    Degree (both m t (r+1)) d (fun w ↦ f (move w)) := by
  refine MajorityBasis.subst h move ?_
  rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
  · cases i using Fin.cases with
    | zero => exact .var (.inr ⟨0,j,rfl⟩)
    | succ i =>
      refine .var (.inl ⟨i,j,?_⟩)
      funext w
      simp only [move,MajorityBasis.input,tail]
  exact .var (.inr ⟨i.succ,j,rfl⟩)

end

end

/-! ## Shifting one block to the majority side of a correlation -/

section
variable {m t r d : ℕ}
local notation "K" => ZMod 2
local notation "Block" => Finset (Fin (2*m+1))
local notation "Point" => Cube m t
local notation "Rest" => Cube m r
local notation "Space" => Cube m t × Cube m r

noncomputable def sigma (x : Block) : ℂ := (sign (maj x) : ℂ)

noncomputable def mixed (φ : Block → ℂ) (f : (Space) → K) : ℂ :=
  𝔼 X : Point, 𝔼 Y : Rest, (∏ i, φ (X i)) * (∏ j, sigma (Y j)) * (sign (f (X,Y)) : ℂ)

theorem split (H : Cube m (t+1) → ℂ) :
    (𝔼 X, H X) = 𝔼 z : Block, 𝔼 X : Point, H (prepend z X) := by
  have he := Fintype.expect_equiv (Fin.consEquiv (n := t) (fun _ ↦ Block))
    (fun v ↦ H (prepend v.1 v.2)) H (fun _ ↦ rfl)
  rw [← univ_product_univ,expect_product] at he
  exact he.symm

theorem first (φ : Block → ℂ) (f : Cube m (t+1) × Cube m r → K) :
    mixed φ f = 𝔼 z : Block, φ z * mixed φ (fun w ↦ f (freeze z w)) := by
  unfold mixed
  rw [split]
  simp only [Fin.prod_univ_succ (n := t),head,tail,freeze,mul_expect,mul_assoc]

theorem second (φ : Block → ℂ) (f : Cube m (t+1) × Cube m r → K) :
    mixed φ (fun w ↦ f (move w)) =
      𝔼 z : Block, sigma z * mixed φ (fun w ↦ f (freeze z w)) := by
  unfold mixed
  conv_rhs => simp only [mul_expect]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun X _ ↦ ?_
  rw [split]
  refine expect_congr rfl fun z _ ↦ expect_congr rfl fun Y _ ↦ ?_
  simp only [Fin.prod_univ_succ (n := r),head,tail,move,freeze]
  ring

end

/-! ## The all-majority term and the residual factor -/

section
variable {m t r d : ℕ}
local notation "K" => ZMod 2
local notation "Block" => Finset (Fin (2*m+1))
local notation "Rest" => Cube m r
local notation "α₀" => MajorityAgreement.rate d m

theorem endpoint (φ : Block → ℂ) {f : Cube m 0 × Cube m r → K}
    (hf : Degree (both m 0 r) d f) : ‖mixed φ f‖ ≤ α₀ ^ r := by
  have hd (X : Cube m 0) : Degree (bits m r) d (fun Y ↦ f (X,Y)) := by
    refine MajorityBasis.subst hf (fun Y ↦ (X,Y)) ?_
    rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
    · exact Fin.elim0 i
    exact .var ⟨i,j,rfl⟩
  refine (PhasePacking.norm_average _).trans (expect_le univ_nonempty fun X _ ↦ ?_)
  have he : (𝔼 Y : Rest, (∏ i, φ (X i)) * (∏ j, sigma (Y j)) * (sign (f (X,Y)) : ℂ)) =
      ((𝔼 Y : Rest, sign (parity Y) * sign (f (X,Y)) : ℝ) : ℂ) := by
    simp only [Fintype.prod_empty,one_mul,Complex.ofReal_expect,Complex.ofReal_mul,
      MajorityAgreement.signs,Complex.ofReal_prod,sigma]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact MajorityAgreement.correlation (hd X)

noncomputable def residue (φ : Block → ℂ) (c : ℂ) (z : Block) := φ z - c * sigma z

noncomputable def cost (φ : Block → ℂ) (c : ℂ) (d : ℕ) :=
  ‖c‖ * MajorityAgreement.rate d m + 𝔼 z, ‖residue φ c z‖

theorem nonneg (φ : Block → ℂ) (c : ℂ) (d : ℕ) : 0 ≤ cost φ c d :=
  add_nonneg (mul_nonneg (norm_nonneg _) (MajorityAgreement.nonneg _ _))
    (expect_nonneg fun _ _ ↦ norm_nonneg _)

theorem expansion (φ : Block → ℂ) (c : ℂ) (f : Cube m (t+1) × Cube m r → K) :
    mixed φ f = c * mixed φ (fun w ↦ f (move w)) +
      𝔼 z : Block, residue φ c z * mixed φ (fun w ↦ f (freeze z w)) := by
  rw [first,second,mul_expect,← expect_add_distrib]
  refine expect_congr rfl fun z _ ↦ ?_
  rw [residue]
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.MajorityTransfer
