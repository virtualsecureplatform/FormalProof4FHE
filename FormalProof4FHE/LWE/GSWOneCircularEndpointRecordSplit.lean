import FormalProof4FHE.LWE.GSWOneCircularOmittedSitesRelation
import FormalProof4FHE.LWE.GSWOneCircularRecordEnergyProbe

/-! # Expanding the decision by the set of active endpoints -/

open Matrix Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.EndpointRecord

open MarkedCells (Pairs)
open BlockChoice (support Draw)
open WalkLocal (Restricted Bounded Agrees)

open GSWSelfKey Prediction
open NativeDiagonal (probe)
open PairRecord (active coef links trim Stable)

open OmittedSites (short)

/-! ## Describing active pairs by their block indices -/

section
variable {n r b : ℕ} [NeZero r] [NeZero b] (e : Fin r × Fin b ↪ Fin n)
local notation "Places" => Finset (Fin r)
local notation "Graph" => Pairs n
local notation "Edge" => Triangle.Index n
local notation "Pos" => Fin n
local notation "Sites" => Finset (Fin n)
local notation "Place" => Fin r
local notation "X" => Draw r b

noncomputable def index (j : Pos) : Place := (Function.invFun e j).1

theorem index_at (u : Place) (v : Fin b) : index e (e (u,v)) = u := by
  rw [index,Function.leftInverse_invFun e.injective (u,v)]

noncomputable def ends (c : Edge) : Places :=
  {index e (Half.pair c).1,index e (Half.pair c).2}

noncomputable def footprint (S : Graph) := S.biUnion (ends e)

theorem count (S : Graph) : (footprint e S).card ≤ 2*S.card := by
  refine Finset.card_biUnion_le.trans ?_
  rw [mul_comm,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun c _ ↦ (Finset.card_insert_le _ _).trans_eq
    (by rw [Finset.card_singleton])

def selected (x : X) (U : Places) : Sites := U.image fun u ↦ e (u,x u)

def within (x : X) (U : Places) : Graph := active (selected e x U)

omit [NeZero r] [NeZero b] in
theorem same (x y : X) (U : Places) (h : ∀ u ∈ U, x u = y u) :
    within e x U = within e y U := by
  have he : selected e x U = selected e y U :=
    Finset.image_congr fun u hu ↦ by rw [h u hu]
  rw [within,within,he]

omit [NeZero r] [NeZero b] in
theorem sub (x : X) (U : Places) : within e x U ⊆ active (support e x) := by
  have hs : selected e x U ⊆ support e x := by
    exact Finset.image_mono (fun u ↦ e (u,x u)) (Finset.subset_univ U)
  intro c hc
  obtain ⟨h₁,h₂⟩ := (PairRecord.mem _ _).mp hc
  exact (PairRecord.mem _ _).mpr ⟨hs h₁,hs h₂⟩

theorem belongs (x : X) (U : Places) (j : Pos)
    (hj : j ∈ support e x) (hu : index e j ∈ U) : j ∈ selected e x U := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  rw [index_at] at hu
  exact Finset.mem_image.mpr ⟨i,hu,rfl⟩

theorem covered {S : Graph} (x : X) (U : Places)
    (hs : S ⊆ active (support e x)) (hu : footprint e S ⊆ U) : S ⊆ within e x U := by
  intro c hc
  obtain ⟨h₁,h₂⟩ := (PairRecord.mem _ _).mp (hs hc)
  exact (PairRecord.mem _ _).mpr
    ⟨belongs e x U _ h₁ (hu (Finset.mem_biUnion.mpr ⟨c,hc,by simp [ends]⟩)),
      belongs e x U _ h₂ (hu (Finset.mem_biUnion.mpr ⟨c,hc,by simp [ends]⟩))⟩

end

/-! ## The unique set of endpoints of active reads -/

section
variable {n r b : ℕ} [NeZero r] [NeZero b] (e : Fin r × Fin b ↪ Fin n)
local notation "Places" => Finset (Fin r)
local notation "all" => (Finset.univ : Finset (Fin r))
variable (x : Draw r b) (G : Pairs n → Pairs n) (f : Pairs n → ℝ)

noncomputable def weight (d : ℕ) (U : Places) :=
  let S := within e x U
  if (S ∩ G S).card ≤ d ∧ footprint e (S ∩ G S) = U then f S else 0

def missing (U : Places) :=
  PairRecord.relation e x (G (within e x U) \ within e x U)

omit [NeZero r] [NeZero b] in
theorem consistency (U : Places) :
    PairWalk.empty (missing e x G U) ↔
      active (support e x) ∩ G (within e x U) = within e x U ∩ G (within e x U) := by
  rw [missing,PairRecord.empty,Finset.disjoint_left]
  refine ⟨fun h ↦ Finset.Subset.antisymm ?_
    (Finset.inter_subset_inter (sub e x U) (Finset.Subset.refl _)),?_⟩
  · intro c hc
    obtain ⟨ha,hg⟩ := Finset.mem_inter.mp hc
    refine Finset.mem_inter.mpr ⟨?_,hg⟩
    by_contra hn
    exact h ha (Finset.mem_sdiff.mpr ⟨hg,hn⟩)
  intro h c ha hg
  obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
  exact hn (Finset.mem_inter.mp (h ▸ (Finset.mem_inter.mpr ⟨ha,hg⟩))).1

theorem true_set {U : Places}
    (he : footprint e (active (support e x) ∩ G (active (support e x))) = U) :
    active (support e x) ∩ G (active (support e x)) =
      within e x U ∩ G (active (support e x)) := by
  apply Finset.Subset.antisymm
  · exact Finset.subset_inter (covered e x U Finset.inter_subset_left he.subset)
      Finset.inter_subset_right
  exact Finset.inter_subset_inter (sub e x U) (Finset.Subset.refl _)

theorem entry (hs : Stable G f) (d : ℕ) (U : Places) :
    weight e x G f d U * (if PairWalk.empty (missing e x G U) then 1 else 0) =
      if footprint e (active (support e x) ∩ G (active (support e x))) = U then
        trim d (active (support e x)) G f else 0 := by
  let H := active (support e x)
  let S := within e x U
  by_cases h : PairWalk.empty (missing e x G U)
  · have he : H ∩ G S = S ∩ G S := (consistency e x G U).mp h
    obtain ⟨hg,hf⟩ := hs S H he.symm
    rw [ite_eq_left h,mul_one]
    change (if (S ∩ G S).card ≤ d ∧ footprint e (S ∩ G S) = U then f S else 0) =
      if footprint e (H ∩ G H) = U then trim d H G f else 0
    rw [← he,hg,hf,trim]
    split_ifs <;> simp_all only [and_self,not_true_eq_false]
  rw [ite_eq_right h,mul_zero]
  refine (ite_eq_right ?_).symm
  intro hh
  have he : H ∩ G H = S ∩ G H := true_set e x G hh
  obtain ⟨hg,_⟩ := hs H S he
  rw [hg] at he
  exact h ((consistency e x G U).mpr he)

theorem split_test (hs : Stable G f) (d : ℕ) :
    trim d (active (support e x)) G f = ∑ U ∈ short all (2*d),
      weight e x G f d U * (if PairWalk.empty (missing e x G U) then 1 else 0) := by
  simp_rw [entry e x G f hs]
  let H := active (support e x)
  let S := H ∩ G H
  rw [Finset.sum_ite_eq]
  by_cases h : S.card ≤ d
  · have hu : footprint e S ∈ short all (2*d) :=
      OmittedSites.mem.mpr ⟨Finset.subset_univ _,(count e S).trans (Nat.mul_le_mul_left _ h)⟩
    exact (ite_eq_left hu).symm
  have hn : trim d H G f = 0 := ite_eq_right h
  rw [show trim d (active (support e x)) G f = 0 from hn,ite_self]

end

end FormalProof4FHE.LWE.GSWOneCircular.EndpointRecord
