import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitParity

/-! # Products of error parities and their second moment -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


variable (A C : Finset (Fin (dimension k)))

def oddSet := (A ∪ C) \ (A ∩ C)

theorem cross_law (x : X) :
    errChar k f A x * errChar k f C x = errChar k f (oddSet k A C) x := by
  have hi : A ∩ C ⊆ A ∪ C := (Finset.inter_subset_left).trans Finset.subset_union_left
  have hs : errChar k f (A ∩ C) x * errChar k f (A ∩ C) x = 1 := by
    unfold errChar
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    unfold matchSign
    split <;> norm_num
  unfold errChar oddSet at *
  rw [← Finset.prod_union_inter,← Finset.prod_sdiff hi,mul_assoc,hs,mul_one]

theorem odd_nonempty (h : A ≠ C) : (oddSet k A C).Nonempty := by
  by_contra hn
  have hs : A ∪ C ⊆ A ∩ C := by
    intro i hi
    exact by_contra fun h' ↦ hn ⟨i,Finset.mem_sdiff.mpr ⟨hi,h'⟩⟩
  exact h (Finset.Subset.antisymm (Finset.subset_union_left.trans
    (hs.trans Finset.inter_subset_right)) (Finset.subset_union_right.trans
    (hs.trans Finset.inter_subset_left)))

theorem odd_size : (oddSet k A C).card ≤ A.card + C.card :=
  (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_union_le _ _)

noncomputable def partialWin :=
  expectation 𝒯 fun x ↦ if takeBits k S (f (save x.2)) = takeBits k S x.1 then (1:ℝ) else 0

theorem partial_ge : wins k f ≤ partialWin k f S := by
  rw [wins_target]
  apply Span.mono_E
  intro x
  split
  · rename_i h
    simp [h]
  split <;> norm_num

variable (d : ℕ)


theorem energy_lower :
    (Fintype.card (↥(S.powersetCard d)) : ℝ)^2 * partialWin k f S ≤
      expectation 𝒯 (fun x ↦ (∑ a : ↥(S.powersetCard d), errChar k f a.val x)^2) := by
  rw [partialWin,← expectation_const_mul]
  apply Span.mono_E
  intro x
  split
  · rename_i h
    have he (a : ↥(S.powersetCard d)) : errChar k f a.val x = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have ht : f (save x.2) i = x.1 i := congrFun h
        ⟨i,(Finset.mem_powersetCard.mp a.property).1 hi⟩
      simp [matchSign,ht]
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,le_refl]
  rw [mul_zero]
  exact sq_nonneg _

theorem second_bound {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (p : ProbComp α) (g : β → α → ℝ) (ε : ℝ)
    (h : ∀ a b, expectation p (fun x ↦ g a x * g b x) ≤ ε + if a = b then 1 else 0) :
    (expectation p fun x ↦ (∑ a, g a x)^2) ≤
      (Fintype.card β : ℝ)^2 * ε + Fintype.card β := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum,sum_expect]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦
    Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ h b a))).trans ?_
  simp [Finset.sum_add_distrib,mul_assoc]

theorem energy_upper (ε : ℝ) (hp : 0 ≤ ε)
    (h : ∀ a : Finset I, a ⊆ S → a.Nonempty → a.card ≤ d+d →
      |expectation 𝒯 (errChar k f a)| ≤ ε) :
    let n := (Fintype.card (↥(S.powersetCard d)) : ℝ)
    n^2 * partialWin k f S ≤ n^2 * ε + n := by
  let L := ↥(S.powersetCard d)
  let n := (Fintype.card L : ℝ)
  have he (a b : L) : (expectation 𝒯 fun x ↦ errChar k f a.val x * errChar k f b.val x)
      ≤ ε + if a = b then 1 else 0 := by
    simp only [cross_law]
    by_cases hab : a = b
    · subst b
      simp [oddSet,errChar,expectation_const,hp]
    rw [ite_eq_right hab,add_zero]
    obtain ⟨ha,ha'⟩ := Finset.mem_powersetCard.mp a.property
    obtain ⟨hb,hb'⟩ := Finset.mem_powersetCard.mp b.property
    exact (le_abs_self _).trans (h _ (Finset.sdiff_subset.trans (Finset.union_subset ha hb))
      (odd_nonempty k _ _ (fun e ↦ hab (Subtype.ext e)))
      ((odd_size k _ _).trans (by rw [ha',hb'])))
  exact (energy_lower k f S d).trans
    (second_bound 𝒯 (fun a : L ↦ errChar k f a.val) ε he)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
