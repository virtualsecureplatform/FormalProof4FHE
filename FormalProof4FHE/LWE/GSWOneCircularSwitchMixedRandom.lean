import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedColumns

/-! # Hitting retained columns with a uniform block of secret coordinates -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters GSWSampling GSWSelfKey GSWQuadraticPreimageGSW

variable {n d m q : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p

def pair : Fin M → Option (Fin n × Fin n) :=
  Fin.addCases (fun _ ↦ none) fun c ↦
    ((fullLayout g n).coordinate c).map (fun j ↦ (encryptedIndex g c,j))

def internalPair (S : Groups n) (a : Option (Fin n × Fin n)) : Bool :=
  match a with
  | none => false
  | some (x,y) => decide (x ≠ y ∧ x ∈ S ∧ y ∈ S)

def group (S : Groups n) : Groups M :=
  Finset.univ.filter fun c ↦ internalPair S (pair g p c)

theorem covers_group {S : Groups n} (hs : d ≤ S.card) :
    covers g p (Interaction.layout hs) (group g p S) := by
  let e := Interaction.layout hs
  have hin (i : Fin d) : e (.inl i) ∈ S :=
    inside_sub hs (((Interaction.inside hs).orderIsoOfFin (inside_card hs)) i).property
  intro j hj s
  rw [← Orbit.phase]
  revert hj
  refine Fin.addCases (m := p) (n := columns g n) (fun _ _ ↦ ?_) (fun c h ↦ ?_) j
  · simp [Orbit.spread]
  cases hc : (fullLayout g n).coordinate c with
  | none => simp [Orbit.spread,hc]
  | some y =>
    have hn : ¬ (encryptedIndex g c ≠ y ∧ encryptedIndex g c ∈ S ∧ y ∈ S) := by
      intro hy
      apply h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simp [pair,hc,internalPair,hy]
    simp only [Orbit.spread,Fin.addCases_right,hc]
    apply mul_eq_zero_of_right
    obtain ⟨a,ha⟩ := e.surjective (encryptedIndex g c)
    obtain ⟨b,hb⟩ := e.surjective y
    rw [← ha,← hb] at hn ⊢
    cases a with
    | inr a => simp [Orbit.scalar,e]
    | inl a =>
      cases b with
      | inr b => simp [Orbit.scalar,e]
      | inl b =>
        have hab : a = b := by
          by_contra hne
          exact hn ⟨fun he ↦ hne (Sum.inl.inj (e.injective he)),hin _,hin _⟩
        simp [Orbit.scalar,e,hab]

variable (U : Groups n → Groups m)

def touch (C : Groups m) (S : Groups n) : ℝ :=
  if Disjoint C (U S) then 0 else 1

noncomputable def rate (d : ℕ) (C : Groups m) :=
  𝔼 S ∈ Interaction.layer n d, touch U C S

theorem interval (d : ℕ) (C : Groups m) : rate U d C ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.expect_nonneg fun _ _ ↦ by unfold touch; split <;> norm_num
  rcases (Interaction.layer n d).eq_empty_or_nonempty with h|h
  · simp [rate,h]
  exact Finset.expect_le h fun _ _ ↦ by unfold touch; split <;> norm_num

theorem union_le (d : ℕ) (C : Groups m) : rate U d C ≤ ∑ c ∈ C, rate U d {c} := by
  unfold rate
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun S _ ↦ ?_
  have hn (c : Fin m) : 0 ≤ touch U {c} S := by unfold touch; split <;> norm_num
  by_cases h : Disjoint C (U S)
  · simp only [touch,h,↓reduceIte]
    exact Finset.sum_nonneg fun c _ ↦ hn c
  obtain ⟨c,hc,hj⟩ := Finset.not_disjoint_iff.mp h
  refine le_trans ?_ (Finset.single_le_sum (f := fun c ↦ touch U {c} S)
    (fun c _ ↦ hn c) hc)
  simp [touch,h,hj]

theorem singleton (hd : d ≤ n) (c : Fin M) :
    rate (group g p) d {c} ≤ (d.choose 2 : ℝ) / n.choose 2 := by
  unfold rate
  cases hc : pair g p c with
  | none =>
    simp [touch,group,hc,internalPair]
    positivity
  | some a =>
    obtain ⟨x,y⟩ := a
    by_cases h : x = y
    · simp [touch,group,hc,internalPair,h]
      positivity
    have he (S : Groups n) : touch (group g p) {c} S = monomialAt {x,y} S := by
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
        simp [touch,group,hc,internalPair,h,monomialAt,Finset.subset_iff,hx,hy]
    simp_rw [he]
    rw [Finset.expect_eq_sum_div_card,Interaction.count,← Interaction.mean,
      monomial_mean _ _ hd]
    simp [h]

theorem sparse (hd : d ≤ n) (C : Groups M) :
    rate (group g p) d C ≤ C.card * ((d.choose 2 : ℝ) / n.choose 2) := by
  refine (union_le _ _ _).trans ((Finset.sum_le_sum fun c _ ↦ singleton g p hd c).trans_eq ?_)
  simp [nsmul_eq_mul]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random
