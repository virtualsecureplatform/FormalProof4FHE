import FormalProof4FHE.LWE.GSWOneCircularChoiceTableLayout

/-! # Exact sparse displacement in an ordinary table -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ChoiceTable

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Extrapolate (score)
open BoundedMoment
open StoredParity.Circuit (Circular)
open TFHE.NoiseBounds GSWQuadraticPreimageGSW
open NativeBias (uniform_average iid_average)
open HelperEntropy (padding modulus_split high)
open Recycle (encode rows)
open NativeTriangle (realCost correction reader raiseBatch compiled_bound)
open PrecisionGates (twoWidths twoWidths_fits)

open NativeTriangle (DimFamily)
open BareTriangle (Ready Secure gap observer)
open BlockChoice (Draw cells countAt)
open HiddenPositions (Enough)
open FreshSphere (order)

/-! ## A sum of independent selected entries and one marked cell per block pair -/

section

variable {r b d q : ℕ} [NeZero q] (e : Fin r × Fin b ↪ Fin d) (x : Draw r b)
local notation "s" => BlockChoice.secret e x
local notation "L" => d.choose 2
local notation "Q" => ZMod q
local notation "table" => Recycle.Table (Recycle.Vec q d) (d.choose 2)
local notation "errors" => Fin (d.choose 2) → ZMod q

omit [NeZero q] in
theorem selected (z : Recycle.Vec q d) : binaryEmbed s ⬝ᵥ z = ∑ i, z (e (i,x i)) := by
  have h : Function.Injective (fun i ↦ e (i,x i)) := by
    intro i j h
    exact congrArg Prod.fst (e.injective h)
  have he (i : Fin d) : binaryEmbed s i * z i =
      if i ∈ BlockChoice.support e x then z i else 0 := by
    by_cases hi : i ∈ BlockChoice.support e x <;>
      simp [binaryEmbed,BlockChoice.secret,SparseFlip.indicator,hi]
  unfold dotProduct
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,BlockChoice.support,
    Finset.sum_image h.injOn]

def marked (c : Triangle.Index d) :=
  ∃ i j : Fin d, ∃ h : i < j, Triangle.rank i j h = c ∧
    i ∈ BlockChoice.support e x ∧ j ∈ BlockChoice.support e x

theorem marked_slot (i j : Fin r) (a z : Fin b) (h : e (i,a) ≠ e (j,z)) :
    marked e x (Triangle.slot _ _ h) ↔ x i = a ∧ x j = z := by
  have hh (u v : Fin d) (hu : u < v) :
      marked e x (Triangle.rank u v hu) ↔ u ∈ BlockChoice.support e x ∧
        v ∈ BlockChoice.support e x := by
    constructor
    · rintro ⟨c,f,hc,he,ha,hb⟩
      obtain ⟨rfl,rfl⟩ := Triangle.unique hc hu he
      exact ⟨ha,hb⟩
    · exact fun ⟨ha,hb⟩ ↦ ⟨_,_,hu,rfl,ha,hb⟩
  rw [Triangle.slot,hh]
  rcases lt_or_gt_of_ne h with h|h
  · rw [min_eq_left h.le,max_eq_right h.le,BlockChoice.mem,BlockChoice.mem]
  · rw [min_eq_right h.le,max_eq_left h.le,BlockChoice.mem,BlockChoice.mem,and_comm]

omit [NeZero q] in
theorem shift (a : ℕ) (c : Triangle.Index d) :
    Triangle.signal (q := q) a s c = if marked e x c then -(2:Q)^a else 0 := by
  by_cases h : marked e x c
  · rw [ite_eq_left h]
    unfold marked at h
    simp only [Triangle.signal,BlockChoice.secret,SparseFlip.indicator,decide_eq_true_eq]
    exact ite_eq_left h
  rw [ite_eq_right h]
  unfold marked at h
  simp only [Triangle.signal,BlockChoice.secret,SparseFlip.indicator,decide_eq_true_eq]
  exact ite_eq_right h

noncomputable def tableView (a : ℕ) (flag : Bool) (A : table) (f : errors) :
    BatchTranscript Q d L :=
  (rows A,fun c ↦ (∑ i, A c (e (i,x i))) + f c -
    if flag = true ∧ marked e x c then (2:Q)^a else 0)

omit [NeZero q] in
theorem formula (a : ℕ) (flag : Bool) (A : table) (f : errors) :
    encode (binaryEmbed s) A (f + if flag then Triangle.signal a s else 0) =
      tableView e x a flag A f := by
  refine Prod.ext rfl ?_
  funext c
  change binaryEmbed s ⬝ᵥ A c + (f c + (if flag then Triangle.signal a s else (0:errors)) c)
    = (∑ i, A c (e (i,x i))) + f c - if flag = true ∧ marked e x c then (2:Q)^a else 0
  cases flag <;> by_cases h : marked e x c <;> simp [selected,shift,h,sub_eq_add_neg,add_assoc]

theorem sample_law (a : ℕ) (χ : ProbComp Q) (flag : Bool) :
    BareTriangle.sample a χ s flag = (do
      let f ← ProbComp.sampleIID (d.choose 2) χ
      let A ← $ᵗ table
      return tableView e x a flag A f) := by
  simp only [BareTriangle.sample,formula]

end

/-! ## Exactly one changed entry for each pair of distinct blocks -/

section

variable {r d b : ℕ}

theorem pair_lt (c : Triangle.Index r) : (Half.pair c).1 < (Half.pair c).2 := by
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  rw [Half.pair_rank]
  exact h

def along (f : Fin r ↪o Fin d) (c : Triangle.Index r) : Triangle.Index d :=
  Triangle.rank _ _ (f.strictMono (pair_lt c))

theorem along_rank (f : Fin r ↪o Fin d) (i j : Fin r) (h : i < j) :
    along f (Triangle.rank i j h) = Triangle.rank _ _ (f.strictMono h) := by
  simp [along,Half.pair_rank]

theorem one (f : Fin r ↪o Fin d) : Function.Injective (along f) := by
  intro c t ht
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  obtain ⟨u,v,z,rfl⟩ := Triangle.covers t
  rw [along_rank,along_rank] at ht
  have hv := Triangle.unique _ _ ht
  obtain rfl := f.injective hv.1
  obtain rfl := f.injective hv.2
  rfl

theorem number (e : Fin r × Fin b ↪ Fin d) (x : Draw r b) :
    (Finset.univ.filter (marked e x)).card = r.choose 2 := by
  let U := BlockChoice.support e x
  let f := U.orderEmbOfFin (BlockChoice.size e x)
  have hr : Set.range f = ↑U := Finset.range_orderEmbOfFin _ _
  have hm : Finset.univ.filter (marked e x) = Finset.univ.image (along f) := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,j,h,rfl,hi,hj⟩
      obtain ⟨u,rfl⟩ := show i ∈ Set.range f from hr.symm ▸ hi
      obtain ⟨v,rfl⟩ := show j ∈ Set.range f from hr.symm ▸ hj
      have hu := f.lt_iff_lt.mp h
      exact ⟨_,Finset.mem_univ _,along_rank f u v hu⟩
    · rintro ⟨t,_,rfl⟩
      obtain ⟨i,j,h,rfl⟩ := Triangle.covers t
      rw [along_rank]
      exact ⟨_,_,_,rfl,Finset.orderEmbOfFin_mem _ _ i,Finset.orderEmbOfFin_mem _ _ j⟩
  rw [hm,Finset.card_image_of_injective _ (one _),Finset.card_univ]
  exact Fintype.card_fin _

end

/-! ## Explicit sampling law of the two smaller inputs -/

section

variable (l k : ℕ)
local notation "d" => DimFamily.len (blocks l) k
local notation "p" => modulus (atRoot k)
local notation "idx" => atRoot k
local notation "b" => width (atRoot k) - 2*scale k
local notation "table" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "test" => NativeTriangle.Table (blocks l) k → ProbComp Bool

theorem equation (h : area l k ≤ (blocks l).len k) (x : Input l k) (flag : Bool) :
    BareTriangle.view (blocks l) k (key l k x) flag = (do
      let f ← ProbComp.sampleIID (Nat.choose d 2) (narrow idx)
      let A ← $ᵗ table
      return tableView (BlockChoice.place h) x b flag A f) := by
  rw [key_eq h,BareTriangle.view,sample_law]

theorem explicit_gap (h : area l k ≤ (blocks l).len k) (F : test) :
    gap (blocks l) k (key l k) F =
      |𝔼 x : Input l k, expectation (ProbComp.sampleIID (Nat.choose d 2) (narrow idx))
        (fun f ↦ 𝔼 A : table,
          ((Pr[= true | F (tableView (BlockChoice.place h) x b true A f)]).toReal -
           (Pr[= true | F (tableView (BlockChoice.place h) x b false A f)]).toReal))| := by
  simp only [gap,equation l k h,score,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Finset.expect_sub_distrib,SquaredBias.expectation_sub]

end

end FormalProof4FHE.LWE.GSWOneCircular.ChoiceTable
