module
public import FormalProof4FHE.TFHE.PBSHistoryDensity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Density

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (reuse : Bool)
local notation "S" => withRing s R
local notation "B₂" => second reuse a b
local notation "A" => admits s t R r a b i j reuse

def high (W : SwitchMasks) := A W ∧ ¬ inWindow s t R r a B₂ i j W ∧
  exceeds s (query S t r a B₂ W) margin r

def medium (W : SwitchMasks) := A W ∧ ¬ inWindow s t R r a B₂ i j W ∧
  mid s (observed S t r a B₂ W) ∧ exceeds s (query S t r a B₂ W) (Wide.budget stock) r

def rot (W : SwitchMasks) := parentPass s t R r a b i j reuse W ∧ rotationBody s t R r a B₂ i j W

variable (rows : RowLaws stock)
theorem single_bound {bits : ℕ} {q : ℚ} (hs : single a b reuse = true) (p : Vector × Vector) (ok : fits bits q (addressProxy stock) = true) :
    (rowDist rows).real {w | ∃ z, exceeds s (possibilities s t R w a b reuse p z) q w} ≤
      2^11/2^(bits+1) := by
  rw [← (blend_law rows).hasLaw.measureReal_eq
    (p := fun w => ∃ z, exceeds s (possibilities s t R w a b reuse p z) q w)
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by positivity)
  intro x
  let events := fun z : Fin 2048 =>
    {u | exceeds s (possibilities s t R x a b reuse p (z,z)) q (blend x u)}
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le events).trans
    ((Finset.sum_le_sum (fun z _ => ks_fixed rows s t
      (possibilities s t R x a b reuse p (z,z)) x ok)).trans ?_))
  · rintro u ⟨z,hz⟩
    obtain ⟨k,hk⟩ := diagonal s t R (blend x u) a b reuse hs p z
    rw [hk] at hz
    refine Set.mem_iUnion.mpr ⟨k,?_⟩
    simp only [possibilities,candidate_blend] at hz
    exact hz
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [div_eq_mul_inv]

theorem scaled_choice {bits : ℕ} {q : ℚ} (p : Vector × Vector)
    (ok : fits bits q (addressProxy stock) = true) :
    factor a b reuse * (rowDist rows).real
      {w | ∃ z, exceeds s (possibilities s t R w a b reuse p z) q w} ≤ 2^22/2^(bits+1) := by
  unfold factor
  split
  · rename_i hs
    refine (mul_le_mul_of_nonneg_left (single_bound s t R a b reuse rows hs p ok)
      (by norm_num : (0:ℝ) ≤ 2048)).trans ?_
    norm_num [div_eq_mul_inv,← mul_assoc]
  rw [one_mul]
  exact choice_bound s t R a b reuse rows p ok

theorem high_bound :
    (dist rows).real {w | high s t R w.2 a b i j reuse w.1} ≤ 2/2^46 := by
  let g := fun w : (Vector × Vector) × RowWords =>
    ∃ z, exceeds s (possibilities s t R w.2 a b reuse w.1 z) margin w.2
  refine (scale_compare (rowDist rows)
    (fun w : Point => high s t R w.2 a b i j reuse w.1) g (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (factor_pos a b reuse).le) ?_).trans ?_
  · intro x
    apply pair s t R x a b reuse (leftKS s t R x a b i j reuse) margin (2 * factor a b reuse) (mul_nonneg (by norm_num) (factor_pos a b reuse).le)
    rintro W ⟨ha,hn,he⟩
    exact ⟨⟨ha.1,hn⟩,(ha.2.2.resolve_left hn).1,he⟩
  rw [mul_assoc]
  have hh : factor a b reuse * ((uniform (Vector × Vector)).prod (rowDist rows)).real (Set.ofPred g) ≤
      2^22/2^(67+1) := by
    have hp := factor_pos a b reuse
    rw [mul_comm, ← le_div_iff₀ hp]
    apply Gates.average _ _ (by positivity)
    intro p
    rw [le_div_iff₀ hp,mul_comm]
    exact scaled_choice s t R a b reuse rows p margin_ok
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

theorem medium_bound :
    (dist rows).real {w | medium s t R w.2 a b i j reuse w.1} ≤ 2/2^48 := by
  let g := fun w : (Vector × Vector) × RowWords =>
    ∃ z, exceeds s (possibilities s t R w.2 a b reuse w.1 z) (Wide.budget stock) w.2
  refine (scale_compare (rowDist rows)
    (fun w : Point => medium s t R w.2 a b i j reuse w.1) g
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2/2^18) (factor_pos a b reuse).le) ?_).trans ?_
  · intro x
    apply pair s t R x a b reuse (leftMid s t R x a b i j reuse)
      (Wide.budget stock) (2/2^18 * factor a b reuse) (mul_nonneg (by norm_num) (factor_pos a b reuse).le)
    rintro W ⟨ha,hn,hm,he⟩
    exact ⟨⟨⟨ha.1,hn⟩,hm⟩,(ha.2.2.resolve_left hn).2.resolve_left (not_not.mpr hm),he⟩
  have hok : fits 51 (Wide.budget stock) (addressProxy stock) = true := by decide +kernel
  rw [mul_assoc]
  have hh : factor a b reuse * ((uniform (Vector × Vector)).prod (rowDist rows)).real (Set.ofPred g) ≤
      2^22/2^(51+1) := by
    have hp := factor_pos a b reuse
    rw [mul_comm, ← le_div_iff₀ hp]
    apply Gates.average _ _ (by positivity)
    intro p
    rw [le_div_iff₀ hp,mul_comm]
    exact scaled_choice s t R a b reuse rows p hok
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2/2^18)).trans (by norm_num)

theorem rot_bound :
    (dist rows).real {w | rot s t R w.2 a b i j reuse w.1} ≤ 1022/2^52 := by
  let g := fun w : Vector × RowWords => candidates t (offsets i j) s R w.1 w.2
  refine (scale_compare (rowDist rows) (fun w : Point => rot s t R w.2 a b i j reuse w.1)
    g (by norm_num : (0:ℝ) ≤ 2) ?_).trans ?_
  · intro x
    exact parent s t R x a b i j reuse (rotationBody s t R x a B₂ i j)
      (fun v => candidates t (offsets i j) s R v x) (rotation_transfer s t R x a B₂ i j)
  have hh : ((uniform Vector).prod (rowDist rows)).real (Set.ofPred g) ≤ 511/2^52 := by
    apply Gates.average _ _ (by norm_num)
    intro v
    have : IsProbabilityMeasure (pairNoise rows) := by unfold pairNoise; infer_instance
    have he : HasLaw Prod.fst (rowDist rows) (noises rows) := measurePreserving_fst.hasLaw
    have hc := candidates_bound rows t (offsets i j) s R v
    rw [he.measureReal_eq (p := candidates t (offsets i j) s R v)
      ((Set.to_countable _).measurableSet)] at hc
    exact hc.trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

def rowBad (W : SwitchMasks) :=
  rot s t R r a b i j reuse W ∨ high s t R r a b i j reuse W ∨ medium s t R r a b i j reuse W

theorem rows_bound :
    (dist rows).real {w | rowBad s t R w.2 a b i j reuse w.1} ≤ 2364/2^53 := by
  refine (measureReal_union_le _ _).trans ((add_le_add (rot_bound s t R a b i j reuse rows)
    ((measureReal_union_le _ _).trans (add_le_add (high_bound s t R a b i j reuse rows)
      (medium_bound s t R a b i j reuse rows)))).trans ?_)
  norm_num

theorem signed :
    (𝔼 W, flag (parentPass s t R r a b i j reuse W ∧ largeSwitch S t r a B₂ W)) ≤ 2/2^53 := by
  refine (parent s t R r a b i j reuse (largeSwitch S t r a B₂)
    (fun v => ¬ |signedSum (withRing s R).key (fields v)| < 75) ?_).trans
    ((mul_le_mul_of_nonneg_left (signed_mean S) (by norm_num)).trans (by norm_num))
  intro W he
  rw [observed,fields_eq]
  intro hp
  apply he
  let l := loaded S (query S t r a B₂ W) W
  have hh := Wide.terms l hp
  unfold addr
  simp only [AddressData.term,AddressData.res,fixed_mask] at hh ⊢
  exact hh

theorem gadget (hk : FitsKey joint s) :
    (𝔼 U, 𝔼 V, flag (parentPass s t U r a b i j reuse V ∧
      inWindow s t U r a B₂ i j V ∧ issue (current s t r a B₂ U V) U)) ≤ 2555/2^53 := by
  refine le_trans (b := 𝔼 U, 2 * 𝔼 v, flag (possibleNear s t r i j v U)) ?_ ?_
  · apply Finset.expect_le_expect
    intro U _
    apply parent s t U r a b i j reuse _ (fun v => possibleNear s t r i j v U)
    rintro V ⟨hn,hg⟩
    have hp := realized s t r a B₂ U V
    obtain ⟨k,he⟩ := near_cell s t r i j hp hn
    exact ⟨k,_,hp,⟨hk.low,hk.high⟩,he,hg⟩
  rw [← Finset.mul_expect,Finset.expect_comm]
  have h := Finset.expect_le Finset.univ_nonempty fun v _ => near_bound s t r i j v
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

def loss (w : Sample) :=
  misses s t w.1 w.2.2 a B₂ i j w.2.1 ∧ admits s t w.1 w.2.2 a b i j reuse w.2.1

theorem rounding_bound (hk : FitsKey joint s) :
    (law rows).real {w | parentPass s t w.1 w.2.2 a b i j reuse w.2.1 ∧
      roundingHere s t w.1 w.2.2 a B₂ i j w.2.1} ≤ 2557/2^53 := by
  have hp := measurePreserving_prodAssoc (uniform RingTape) (uniform SwitchMasks) (rowDist rows)
  let f := fun w : Sample => parentPass s t w.1 w.2.2 a b i j reuse w.2.1 ∧
      roundingHere s t w.1 w.2.2 a B₂ i j w.2.1
  unfold law dist
  rw [← hp.hasLaw.measureReal_eq (p := f) ((Set.to_countable _).measurableSet),← uniform_prod]
  have hs : MeasurePreserving Prod.swap ((rowDist rows).prod (uniform (RingTape × SwitchMasks)))
      ((uniform (RingTape × SwitchMasks)).prod (rowDist rows)) := Measure.measurePreserving_swap
  rw [← hs.hasLaw.measureReal_eq (p := fun w => f (MeasurableEquiv.prodAssoc w))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  intro x
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  have h₁ := Finset.expect_le Finset.univ_nonempty fun U _ => signed s t U x a b i j reuse
  refine le_trans ?_ ((add_le_add h₁ (gadget s t x a b i j reuse hk)).trans (by norm_num))
  simp only [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro U _
  apply Finset.expect_le_expect
  intro V _
  apply flag_union
  rintro ⟨hh,hs|hg⟩
  · exact Or.inl ⟨hh,hs⟩
  exact Or.inr ⟨hh,hg⟩

theorem loss_bound (hk : FitsKey joint s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (loss s t a b i j reuse)) ≤ 4921/2^53 := by
  have h : (law rows).real {w | rowBad s t w.1 w.2.2 a b i j reuse w.2.1} ≤ 2364/2^53 := by
    apply Gates.average _ _ (by norm_num)
    exact fun U => rows_bound s t U a b i j reuse rows
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (rounding_bound s t a b i j reuse rows hk) h).trans (by norm_num)))
  rintro ⟨U,V,x⟩ ⟨hm,ht⟩
  by_cases hr : roundingHere s t U x a B₂ i j V
  · exact Or.inl ⟨⟨ht.1,ht.2.1⟩,hr⟩
  obtain ⟨hs,hg⟩ := not_or.mp hr
  right
  by_cases hn : inWindow s t U x a B₂ i j V
  · exact Or.inl ⟨⟨ht.1,ht.2.1⟩,rotate s t U x a B₂ i j V hk ha hm (fun he => hg ⟨hn,he⟩) hn⟩
  rcases outside s t U x a B₂ i j V hk hm hs hn with hq | ⟨hu,hq⟩
  · exact Or.inr (Or.inl ⟨ht,hn,hq⟩)
  exact Or.inr (Or.inr ⟨ht,hn,hu,hq⟩)

end Density
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
