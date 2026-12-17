import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedSweepCoverage
import FormalProof4FHE.LWE.GSWOneCircularShufflePower

/-! # Regrouping the original column coefficients by their distinct unordered pairs -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep.PairSupport
open Interaction Restriction Prediction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters GSWSampling GSWSelfKey

variable {m n d q : ℕ}

abbrev EdgeSet (n : ℕ) := Groups (n.choose 2)

def label (z : Option (Fin n × Fin n)) : EdgeSet n :=
  match z with
  | none => ∅
  | some (i,j) => if h : i ≠ j then {Triangle.slot i j h} else ∅

def clique (S : Groups n) : EdgeSet n :=
  Finset.univ.filter fun e ↦ (Half.pair e).1 ∈ S ∧ (Half.pair e).2 ∈ S

theorem internal_iff (S : Groups n) (z : Option (Fin n × Fin n)) :
    internalPair S z = true ↔ ¬ Disjoint (label z) (clique S) := by
  rcases z with _|⟨i,j⟩
  · simp [internalPair,label]
  by_cases h : i = j
  · simp [internalPair,label,h]
  have hn : i ≠ j := h
  simp [internalPair,label,hn,clique]
  unfold Triangle.slot
  rw [Half.pair_rank]
  rcases lt_or_gt_of_ne h with ht|ht
  · simp [min_eq_left ht.le,max_eq_right ht.le]
  simp [min_eq_right ht.le,max_eq_left ht.le,and_comm]

theorem one_edge (hd : d ≤ n) (e : Triangle.Index n) :
    rate clique d {e} = (d.choose 2 : ℝ) / n.choose 2 := by
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers e
  have he (S : Groups n) : touch clique {Triangle.rank i j h} S = monomialAt {i,j} S := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [touch,clique,Half.pair_rank,monomialAt,Finset.subset_iff,hi,hj]
  unfold rate
  simp_rw [he]
  rw [Finset.expect_eq_sum_div_card,Interaction.count,← Interaction.mean,
    monomial_mean _ _ hd]
  simp [h.ne]

theorem sparse (hd : d ≤ n) (C : EdgeSet n) :
    rate clique d C ≤ C.card * ((d.choose 2 : ℝ) / n.choose 2) := by
  refine (union_le _ _ _).trans_eq ?_
  simp only [one_edge hd,Finset.sum_const,nsmul_eq_mul]

variable (L : Fin m → EdgeSet n)

def support (C : Groups m) := C.biUnion L

def keep (E : EdgeSet n) : Groups m := Finset.univ.filter fun c ↦ L c ⊆ E

theorem inclusion (C : Groups m) (E : EdgeSet n) :
    C ⊆ keep L E ↔ support L C ⊆ E := by
  simp [keep,support,Finset.subset_iff]
  grind

theorem regroup (F : Groups m → ℝ) (E : EdgeSet n) :
    Interaction.coeff (fun G ↦ F (keep L G)) E =
      ∑ C ∈ Finset.univ.filter (fun C ↦ support L C = E), Interaction.coeff F C := by
  rw [← one_mul (Interaction.coeff _ E)]
  refine Internal.Shuffle.unique _ (fun G ↦ ∑ C ∈ Finset.univ.filter
    (fun C ↦ support L C = G), Interaction.coeff F C) 1 ?_ E
  intro R
  rw [one_mul,Interaction.expand F]
  simp only [Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (EdgeSet n)))]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  simp [monomialAt,inclusion]

theorem weighted (F : Groups m → ℝ) (w : EdgeSet n → ℝ) :
    (∑ E, Interaction.coeff (fun G ↦ F (keep L G)) E * w E) =
      ∑ C, Interaction.coeff F C * w (support L C) := by
  simp only [regroup,Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

variable [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p

def labels (c : Fin M) := label (pair g p c : Option (Fin n × Fin n))

theorem same_rate (C : Groups M) (d : ℕ) :
    rate clique d (support (labels g p) C) = rate (group g p) d C := by
  refine Finset.expect_congr rfl fun S _ ↦ ?_
  have he : Disjoint (support (labels g p) C) (clique S) ↔ Disjoint C (group g p S) := by
    simp [support,labels,group,internal_iff,
      Finset.disjoint_left]
    grind
  simp only [touch,he]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep.PairSupport
