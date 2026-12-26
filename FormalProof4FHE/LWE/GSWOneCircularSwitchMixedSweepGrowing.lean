import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedSweepWeight
import Mathlib.Data.Finsupp.Encodable

/-! # A common growing range for all polynomial observer budgets -/

open OracleComp Filter
open scoped FormalProof4FHE BigOperators ENNReal Topology
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep.Growing
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters

theorem schedule {ι : Type} [Nonempty ι] [Countable ι]
    (Q : ι → ℕ → ℕ → Prop)
    (hq : ∀ i c, ∀ᶠ k in atTop, Q i c k) :
    ∃ g : ℕ → ℕ, Monotone g ∧ Tendsto g atTop atTop ∧
      ∀ i, ∀ᶠ k in atTop, ∀ c ≤ g k, Q i c k := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  let ready := fun m k ↦ ∀ i ∈ Finset.range (m+1), ∀ c ∈ Finset.range (m+1), Q (e i) c k
  have hr (m : ℕ) : ∀ᶠ k in atTop, ready m k := by
    exact (eventually_all_finset _).mpr fun i _ ↦
      (eventually_all_finset _).mpr fun c _ ↦ hq (e i) c
  let ok := fun k m ↦ ∀ j ≥ k, ready m j
  let g := fun k ↦ Nat.findGreatest (ok k) k
  have hg : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hr m)
    filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m] with k hk hm
    exact Nat.le_findGreatest hm (show ok k m from fun j hj ↦ hn j (hk.trans hj))
  refine ⟨g,fun _ _ h ↦ Nat.findGreatest_mono (fun _ hu j hj ↦ hu j (h.trans hj)) h,hg,?_⟩
  intro a
  obtain ⟨i,rfl⟩ := he a
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hr 0)
  filter_upwards [eventually_ge_atTop n,hg.eventually (eventually_ge_atTop i)] with k hk hi
  have ho : ok k (g k) := Nat.findGreatest_spec (Nat.zero_le k)
    (show ok k 0 from fun j hj ↦ hn j (hk.trans hj))
  exact fun c hc ↦ ho k le_rfl i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    c (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))

variable {r N : ℕ → ℕ}

noncomputable def gapAt (A : ∀ k, ViewObserver k) (r N : ℕ → ℕ) (c k : ℕ) :=
  |retained A k Finset.univ - Sweep.tail A r N c k|

private theorem diagonal {X : Type} (S : X → Prop) (G : X → ℕ → ℝ) (b : ℕ)
    (hpos : ∀ A k, 0 ≤ G A k)
    (hh : ∀ D : ℕ → X, (∀ k, S (D k)) → negligible (fun k ↦ ENNReal.ofReal (G (D k) k))) :
    ∀ᶠ k : ℕ in atTop, ∀ A : X, S A → (k:ℝ)^b * G A k ≤ 1 / ((k:ℝ)+1) := by
  classical
  by_cases hx : ∃ A : X, S A
  · obtain ⟨A₀,h₀⟩ := hx
    let bad := fun (k : ℕ) (A : X) ↦ S A ∧ 1 / ((k:ℝ)+1) < (k:ℝ)^b * G A k
    have pick (k : ℕ) : ∃ A : X, S A ∧ ((∃ B, bad k B) → bad k A) := by
      by_cases hs : ∃ B, bad k B
      · obtain ⟨B,hB⟩ := hs
        exact ⟨B,hB.1,fun _ ↦ hB⟩
      exact ⟨A₀,h₀,fun h ↦ (hs h).elim⟩
    choose A ha hw using pick
    have ht := (negligible_ofReal_iff (fun k ↦ hpos (A k) k)).mp (hh A ha) (b+1)
    filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      eventually_ge_atTop 1] with k hk hk'
    intro B hB
    refine le_of_not_gt fun h ↦ ?_
    have hs := (hw k ⟨B,hB,h⟩).2
    change 1 / ((k:ℝ)+1) < (k:ℝ)^b * G (A k) k at hs
    change (k:ℝ)^(b+1) * G (A k) k < 1/2 at hk
    have hm : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
    have hj := mul_lt_mul_of_pos_left hs (by linarith : 0 < (k:ℝ))
    have hhalf : (1:ℝ)/2 ≤ k * (1 / ((k:ℝ)+1)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith
    rw [pow_succ',mul_assoc] at hk
    exact (not_lt_of_ge (hhalf.trans hj.le)) hk
  filter_upwards with k
  exact fun A hA ↦ (hx ⟨A,hA⟩).elim

theorem eventually_uniform (hl : Hard r)
    (hn : ∀ᶠ k in atTop, 0 < r k ∧ k+1 ≤ N k ∧ N k * r k ≤ dimension k)
    (P : Polynomial ℕ) (b c : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ A : ∀ k, ViewObserver k, Small A P →
      (k:ℝ)^b * gapAt A r N (c+1) k ≤ 1 / ((k:ℝ)+1) := by
  refine diagonal (fun A ↦ Small A P) (fun A k ↦ gapAt A r N (c+1) k) b
    (fun _ _ ↦ abs_nonneg _) ?_
  intro A ha
  let D : ∀ k, ViewObserver k := fun k ↦ A k k
  have hd : Small D P := fun k ↦ ha k k
  exact Sweep.approximation D hl hd hn (Nat.succ_pos c)

def controls (r N g : ℕ → ℕ) : Prop :=
  ∀ P : Polynomial ℕ, ∀ A : ∀ k, ViewObserver k, Small A P →
    ∀ a : ℕ → ℕ, (∀ᶠ k in atTop, 0 < a k ∧ a k ≤ g k) →
      negligible (fun k ↦ ENNReal.ofReal (gapAt A r N (a k) k))

theorem common (hl : Hard r)
    (hn : ∀ᶠ k in atTop, 0 < r k ∧ k+1 ≤ N k ∧ N k * r k ≤ dimension k) :
    ∃ g : ℕ → ℕ, Monotone g ∧ Tendsto g atTop atTop ∧ controls r N g := by
  let : Countable (Polynomial ℕ) :=
    (show Countable (AddMonoidAlgebra ℕ ℕ) from AddMonoidAlgebra.coeff_injective.countable)
  let Q := fun (i : Polynomial ℕ × ℕ) (c k : ℕ) ↦
    ∀ A : ∀ k, ViewObserver k, Small A i.1 →
      (k:ℝ)^i.2 * gapAt A r N (c+1) k ≤ 1 / ((k:ℝ)+1)
  obtain ⟨f,hf,ht,hq⟩ := schedule Q (fun i c ↦ eventually_uniform hl hn i.1 i.2 c)
  refine ⟨fun k ↦ f k + 1,fun _ _ h ↦ Nat.succ_le_succ (hf h),
    tendsto_atTop_mono (fun k ↦ Nat.le_succ (f k)) ht,?_⟩
  intro P A hA a ha
  rw [negligible_ofReal_iff (fun k ↦ show 0 ≤ gapAt A r N (a k) k from abs_nonneg _)]
  intro b
  have hs : Tendsto (fun k : ℕ ↦ 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun k : ℕ ↦ show (k:ℝ) ≤ k + 1 by linarith) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg (by positivity)
    (abs_nonneg _)) ?_ hs
  filter_upwards [ha,hq (P,b)] with k hk he
  have hh := he (a k - 1) (by omega) A hA
  rw [Nat.sub_add_cancel hk.1] at hh
  exact hh

theorem cubic_common (hl : Hard cubic) :
    ∃ g : ℕ → ℕ, Monotone g ∧ Tendsto g atTop atTop ∧ controls cubic Grid.size g := by
  refine common hl (Eventually.of_forall fun k ↦ ?_)
  have hh : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
  unfold cubic Grid.size
  refine ⟨by positivity,by nlinarith,?_⟩
  rw [← pow_add,show 2+3=5 by decide,hh]
  omega

theorem circular_iff {g a : ℕ → ℕ} (hg : controls r N g)
    (ha : ∀ᶠ k in atTop, 0 < a k ∧ a k ≤ g k)
    {P : Polynomial ℕ} (A : ∀ k, ViewObserver k) (hd : Small A P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |Sweep.tail A r N (a k) k|) := by
  have he (k : ℕ) :
      abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k) -
        |Sweep.tail A r N (a k) k|) ≤ gapAt A r N (a k) k := by
    rw [full]
    exact abs_abs_sub_abs_le _ _
  constructor <;> intro hh <;>
    refine negligible_of_le ?_ (negligible_ofReal_add hh (hg P A hd a ha)) <;>
    intro k <;> apply ENNReal.ofReal_le_ofReal <;>
    linarith [(abs_le.mp (he k)).1,(abs_le.mp (he k)).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep.Growing
