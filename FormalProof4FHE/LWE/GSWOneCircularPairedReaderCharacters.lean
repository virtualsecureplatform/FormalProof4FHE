import FormalProof4FHE.LWE.GSWOneCircularAdviceRankStored
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParitySubstitute

/-! # Counting independent parities from disjoint pairs -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedReader

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard Mixture Builds combine width)
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Parity (walsh emptyBits)
open NativeSpan (walsh_swap walsh_sq)
open DisplacedRank (low low_one column slot address primed primed_left primed_right)

/-! ## Walsh witnesses for upper and lower row rank -/

section

variable {n h : ℕ}
local notation "K" => Bits n
local notation "bn" => Bits n → ℝ

noncomputable def wave (z : K) : bn := fun s ↦ (walsh s z : ℝ)

theorem dot (u v : K) :
    (∑ s, wave u s * wave v s) = if u = v then (Fintype.card K:ℝ) else 0 := by
  have he : Parity.combine u v = emptyBits ↔ u = v := by
    constructor
    · intro h
      funext i
      have hx := congrFun h i
      cases hu : u i <;> cases hv : v i <;> simp_all [Parity.combine,emptyBits]
    rintro rfl
    funext i
    simp [Parity.combine,emptyBits]
  simp only [wave,← NativeBias.character,Parity.orthogonal,he]

theorem independent {I : Type} [Fintype I] (w : I → K) (hw : Function.Injective w) :
    LinearIndependent ℝ (fun i ↦ wave (w i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h : (∑ s, (∑ j, a j * wave (w j) s) * wave (w i) s) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have hs := congrFun ha s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hs
    rw [hs,zero_mul]
  simp only [Finset.sum_mul,mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.mul_sum,dot,hw.eq_iff,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at h
  exact (mul_eq_zero.mp h).resolve_right (by positivity)

theorem lower {X I : Type} [Fintype X] [Fintype I] (A : Matrix X K ℝ)
    (w : I → K) (hw : Function.Injective w)
    (h : ∀ i, wave (w i) ∈ Submodule.span ℝ (Set.range A.row)) :
    Fintype.card I ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_row,← finrank_span_eq_card (independent w hw)]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr h))

theorem upper {X I : Type} [Fintype X] [Fintype I] (A : Matrix X K ℝ)
    (w : I → K) (h : ∀ x, A.row x ∈ Submodule.span ℝ (Set.range (fun i ↦ wave (w i)))) :
    A.rank ≤ Fintype.card I := by
  rw [Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr h))).trans ?_
  exact finrank_range_le_card _

variable {X : Type} (A : Matrix X (Bits n) ℝ)

def Encodes (x : X) (z : K) : Prop :=
  ∃ c : ℝ, c^2 = 1 ∧ ∀ s, 2 * A x s = 1 + c * wave z s

theorem wave_zero (s : K) : wave emptyBits s = 1 := by
  simp [wave,walsh,emptyBits,Parity.bitSign]

theorem read_wave (h₀ : ∃ x, ∀ s, A x s = 1) {z : K} (h : ∃ x, Encodes A x z) :
    wave z ∈ Submodule.span ℝ (Set.range A.row) := by
  obtain ⟨u,hu⟩ := h₀
  obtain ⟨x,c,hc,hx⟩ := h
  have he : wave z = c • ((2:ℝ) • A.row x - A.row u) := by
    ext s
    change wave z s = c * (2 * A x s - A u s)
    rw [hx,hu,add_sub_cancel_left,← mul_assoc,← sq,hc,one_mul]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩))
    (Submodule.subset_span ⟨u,rfl⟩))

theorem span_row {I : Type} (w : I → K) (h₀ : ∃ i, w i = emptyBits)
    (x : X) (h : ∃ i, Encodes A x (w i)) :
    A.row x ∈ Submodule.span ℝ (Set.range (fun i ↦ wave (w i))) := by
  obtain ⟨u,hu⟩ := h₀
  obtain ⟨i,c,_,hi⟩ := h
  have he : A.row x = (1/2:ℝ) • (wave (w u) + c • wave (w i)) := by
    ext s
    change A x s = (1/2:ℝ) * (wave (w u) s + c * wave (w i) s)
    rw [hu,wave_zero,← hi]
    ring
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.subset_span ⟨u,rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)))

end

/-! ## Disjoint pairs and the possible parity supports -/

section

variable {n h : ℕ}
local notation "K" => Bits n
local notation "Point" => Fin n
local notation "Pairs" => (Fin h × Bool) ≃ Fin n
local notation "Block" => Finset (Fin n)

def other (p : Pairs) (j : Point) : Point := p ((p.symm j).1,!(p.symm j).2)

def side (p : Pairs) (j : Point) := (p.symm j).2

theorem side_other (p : Pairs) (j : Point) : side p (other p j) = !side p j := by
  simp [other,side]

theorem other_twice (p : Pairs) (j : Point) : other p (other p j) = j := by
  simp [other]

def Sparse (p : Pairs) (z : K) := ∀ j, z j = true → z (other p j) = false

def select (p : Pairs) (z : K) : K := fun j ↦ z j && !(z (other p j))

theorem select_sparse (p : Pairs) (z : K) : Sparse p (select p z) := by
  intro j hj
  simp only [select,Bool.and_eq_true,Bool.not_eq_true'] at hj
  simp [select,hj.2]

theorem select_eq (p : Pairs) {z : K} (hz : Sparse p z) : select p z = z := by
  funext j
  cases h : z j
  · simp [select,h]
  simp [select,h,hz j h]

def decode (p : Pairs) (v : Fin h → Option Bool) : K :=
  fun j ↦ decide (v (p.symm j).1 = some (p.symm j).2)

theorem code (p : Pairs) {z : K} (hz : Sparse p z) :
    ∃ v, decode p v = z := by
  let v := fun t ↦ if z (p (t,false)) then some false else
    if z (p (t,true)) then some true else none
  refine ⟨v,funext fun j ↦ ?_⟩
  obtain ⟨⟨i,b⟩,rfl⟩ := p.surjective j
  have hh : z (p (i,false)) = true → z (p (i,true)) = false := by
    intro hi
    simpa only [other,Equiv.symm_apply_apply,Bool.not_false] using hz _ hi
  cases b <;> cases hl : z (p (i,false)) <;> cases hr : z (p (i,true)) <;>
    simp_all [decode,v]

theorem code_zero (p : Pairs) : ∃ v, decode p v = emptyBits := by
  exact code p (fun j _ ↦ rfl)

theorem split (p : Pairs) (T : Block) :
    ∃ J : Block, J ⊆ T ∧ T.card ≤ 2*J.card ∧ ∀ j ∈ J, other p j ∉ J := by
  let a := T.filter fun j ↦ side p j = true
  let b := T.filter fun j ↦ ¬side p j = true
  have hc : a.card + b.card = T.card :=
    Finset.card_filter_add_card_filter_not (fun j ↦ side p j = true)
  by_cases h : a.card ≤ b.card
  · refine ⟨b,Finset.filter_subset _ _,by omega,?_⟩
    intro j hj
    have hb := (Finset.mem_filter.mp hj).2
    simp [b,side_other,hb]
  refine ⟨a,Finset.filter_subset _ _,by omega,?_⟩
  intro j hj
  have ha := (Finset.mem_filter.mp hj).2
  simp [a,side_other,ha]

def extend (J : Block) (z : ↥J → Bool) : K :=
  fun j ↦ if h : j ∈ J then z ⟨j,h⟩ else false

theorem extend_injective (J : Block) : Function.Injective (extend J) := by
  intro x y h
  funext i
  simpa only [extend,dite_eq_left i.property] using congrFun h i.val

theorem extend_mem (J : Block) (z : ↥J → Bool) (j : Point) (h : extend J z j = true) :
    j ∈ J := by
  by_contra hn
  simp [extend,hn] at h

theorem extend_sparse (p : Pairs) (J : Block) (hj : ∀ j ∈ J, other p j ∉ J)
    (z : ↥J → Bool) : Sparse p (extend J z) := by
  intro j h
  simp [extend,hj j (extend_mem _ _ _ h)]

theorem many {X : Type} [Fintype X] (A : Matrix X K ℝ) (h₀ : ∃ x, ∀ s, A x s = 1)
    (p : Pairs) (T : Block) (i : Point)
    (hh : ∀ z : K, Sparse p z → (∀ j, z j = true → j ∈ T ∧ j ≠ i) →
      ∃ x, Encodes A x z) :
    2^((T.card-1)/2) ≤ A.rank := by
  obtain ⟨J,hj,hc,hs⟩ := split p (T.erase i)
  have he : ∀ z : ↥J → Bool, ∃ x, Encodes A x (extend J z) := by
    intro z
    refine hh _ (extend_sparse p J hs z) fun j h ↦ ?_
    exact (Finset.mem_erase.mp (hj (extend_mem J z j h))).symm
  refine le_trans ?_ (lower A _ (extend_injective J) (fun z ↦ read_wave A h₀ (he z)))
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool]
  apply Nat.pow_le_pow_right (by decide)
  have := Finset.pred_card_le_card_erase (s := T) (a := i)
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedReader
