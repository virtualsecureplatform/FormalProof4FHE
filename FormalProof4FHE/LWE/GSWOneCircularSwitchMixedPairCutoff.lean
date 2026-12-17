import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedPairSupport

/-! # A growing cutoff counting distinct unordered pairs across all gadget weights -/

open OracleComp Filter
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep.PairSupport
open Interaction Restriction Prediction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters

theorem small_graph {c k d N : ℕ} (hd : 0 < d) (h : d ≤ dimension k) (hn : N*d ≤ dimension k)
    (C : EdgeSet (dimension k)) (hc : C.card ≤ c*N) :
    54 * (widthAt c N : ℝ) * rate clique d C ≤ 1 := by
  have hh : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
  have hp : 0 < ((dimension k).choose 2 : ℝ) := by
    have : 0 < (k+1)^5 := by positivity
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ dimension k)
  have hx : 54 * widthAt c N * C.card ≤ N^2 := by
    calc
      _ ≤ 54 * widthAt c N * (c*N) := Nat.mul_le_mul_left _ hc
      _ = (54*c*widthAt c N)*N := by ring
      _ ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_div_le N (54*c))
  refine (mul_le_mul_of_nonneg_left (sparse h C) (by positivity)).trans ?_
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ hx).trans (ratio hd h hn)


theorem pairs_fit (k : ℕ) : (dimension k).choose 2 ≤ Security.count k := by
  have hh : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
  unfold Security.count
  rw [← rowPolynomial_eval,hh]
  simp only [rowPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  refine (Nat.choose_le_pow _ _).trans ?_
  rw [sq (2*(k+1)^5)]
  exact (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))).trans (Nat.le_add_left _ _)

theorem decay {k c N : ℕ} (hc : 0 < c) (hk : 2*k ≤ N) (hn : 4*(54*c) ≤ N) (m : ℕ) :
    (4:ℝ)^rounds c m * (1/2:ℝ)^(rounds c m * widthAt c N) ≤ (1/2:ℝ)^k := by
  let t := rounds c m
  let u := widthAt c N
  have hu : 4 ≤ u := (Nat.le_div_iff_mul_le (by positivity)).mpr hn
  have he : 2*k ≤ t*u := hk.trans ((Nat.le_mul_of_pos_left _ hc).trans
    ((Nat.le_mul_of_pos_right _ (by unfold bits; positivity)).trans
      (enough hc (by omega : 54*c ≤ N) m).2.2))
  have hx : 2*t+k ≤ t*u := by nlinarith [Nat.mul_le_mul_left t hu]
  change (4:ℝ)^t * (1/2:ℝ)^(t*u) ≤ _
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hx)
      (by positivity : (0:ℝ) ≤ 4^t)).trans_eq ?_
  rw [pow_add,pow_mul,← mul_assoc,← mul_pow]
  norm_num

variable (A : ∀ k, ViewObserver k)

noncomputable def graph (k : ℕ) (G : EdgeSet (dimension k)) :=
  retained A k (keep (labels (native k) (publicSamples k)) G)

theorem agree (k d u t : ℕ) :
    total clique (graph A k) d u t = total (groups k) (retained A k) d u t := by
  unfold total graph
  rw [weighted (labels (native k) (publicSamples k)) (retained A k)
    (fun E ↦ multiplier u t (rate clique d E))]
  simp_rw [same_rate]

noncomputable def residual (r N : ℕ → ℕ) (c k : ℕ) :=
  above clique (graph A k) (r k) (widthAt c (N k))
    (rounds c (Security.count k)) (c*N k)

theorem compare {k c N d : ℕ} (hc : 0 < c) (hk : 2*k ≤ N) (hn : 4*(54*c) ≤ N)
    (hd : 0 < d) (h : d ≤ dimension k) (hfit : N*d ≤ dimension k) :
    let u := widthAt c N
    let t := rounds c (Security.count k)
    |above (groups k) (retained A k) d u t (c*N) -
      above clique (graph A k) d u t (c*N)| ≤ (1/2:ℝ)^k + (1/2:ℝ)^k := by
  obtain ⟨hu,ht,_⟩ := enough hc (by omega : 54*c ≤ N) (Security.count k)
  have hm := mass hc (by omega : 54*c ≤ N) (Security.count k)
  have hl := remove (groups k) (retained A k) hu ht (Grid.bounded A k)
    hm (Sweep.small hd h hfit)
  have hr := remove clique (graph A k) hu ht (fun E ↦ Grid.bounded A k _)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 (Nat.succ_le_succ (pairs_fit k))) _).trans hm)
    (small_graph hd h hfit)
  rw [agree] at hr
  rw [abs_sub_comm] at hl
  have he := decay hc hk hn (Security.count k)
  exact (abs_sub_le _ _ _).trans (add_le_add (hl.trans he) (hr.trans he))

def pairs (k : ℕ) (C : Columns k) :=
  support (labels (native k) (publicSamples k)) C

theorem original_terms (k c : ℕ) :
    residual A cubic Grid.size c k =
      ∑ C ∈ Finset.univ.filter (fun C : Columns k ↦ c*(k+1)^2 < (pairs k C).card),
        Interaction.coeff (retained A k) C * Growing.weightAt c k C := by
  let w := fun E : EdgeSet (dimension k) ↦ if c*(k+1)^2 < E.card then
    multiplier (widthAt c (Grid.size k)) (rounds c (Security.count k))
      (rate clique (cubic k) E) else 0
  have he := weighted (labels (native k) (publicSamples k)) (retained A k) w
  change (∑ E, Interaction.coeff (graph A k) E * w E) = _ at he
  have hh : (Internal.Shuffle.small ((dimension k).choose 2) (c*Grid.size k))ᶜ =
      Finset.univ.filter (fun E : EdgeSet (dimension k) ↦ c*(k+1)^2 < E.card) := by
    ext E
    rw [Finset.mem_compl,Internal.Shuffle.small,Finset.mem_filter,Finset.mem_filter]
    simp [Grid.size]
  rw [residual,above,hh,Finset.sum_filter,Finset.sum_filter]
  simp only [w,mul_ite,mul_zero,same_rate] at he
  exact he

variable {P : Polynomial ℕ} {g a : ℕ → ℕ}

theorem signed (hd : Small A P) (hg : Growing.controls cubic Grid.size g)
    (ha : ∀ᶠ k in atTop, 0 < a k ∧ a k ≤ g k ∧ a k ≤ k+1) :
    negligible (fun k ↦ ENNReal.ofReal
      |retained A k Finset.univ - residual A cubic Grid.size (a k) k|) := by
  have hh := hg P A hd a (ha.mono fun _ h ↦ ⟨h.1,h.2.1⟩)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hh (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [ha,eventually_ge_atTop 215] with k hk ht
  have hn : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
  have hfit : Grid.size k * cubic k ≤ dimension k := by
    rw [Grid.size,cubic,← pow_add,show 2+3=5 by decide,hn]
    omega
  have hw : 4*(54*a k) ≤ Grid.size k := by
    unfold Grid.size
    nlinarith [hk.2.2]
  apply ENNReal.ofReal_le_ofReal
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl
    (compare A hk.1 (by unfold Grid.size; nlinarith) hw (by unfold cubic; positivity)
      (Block.fits k) hfit))

theorem circular_iff (hd : Small A P) (hg : Growing.controls cubic Grid.size g)
    (ha : ∀ᶠ k in atTop, 0 < a k ∧ a k ≤ g k ∧ a k ≤ k+1) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |residual A cubic Grid.size (a k) k|) := by
  have he (k : ℕ) :
      abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k) -
        |residual A cubic Grid.size (a k) k|) ≤
          |retained A k Finset.univ - residual A cubic Grid.size (a k) k| := by
    rw [full]
    exact abs_abs_sub_abs_le _ _
  constructor <;> intro hh <;>
    refine negligible_of_le ?_ (negligible_ofReal_add hh (signed A hd hg ha)) <;>
    intro k <;> apply ENNReal.ofReal_le_ofReal <;>
    linarith [(abs_le.mp (he k)).1,(abs_le.mp (he k)).2]

theorem growing (hl : Hard cubic) :
    ∃ a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧
      ∀ P : Polynomial ℕ, ∀ D : ∀ k, ViewObserver k, Small D P →
        (negligible (fun k ↦ ENNReal.ofReal
          (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
        negligible (fun k ↦ ENNReal.ofReal |residual D cubic Grid.size (a k) k|)) := by
  obtain ⟨f,hf,ht,h⟩ := Growing.cubic_common hl
  let a := fun k ↦ min (f k) (k+1)
  have hu : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun j ↦ ?_
    filter_upwards [ht.eventually (eventually_ge_atTop j),eventually_ge_atTop j] with k h1 h2
    exact le_min h1 (by omega)
  refine ⟨a,fun _ _ h' ↦ min_le_min (hf h') (Nat.succ_le_succ h'),hu,?_⟩
  intro P D hd
  exact circular_iff D hd h ((hu.eventually (eventually_ge_atTop 1)).mono
    fun _ he ↦ ⟨he,min_le_left _ _,min_le_right _ _⟩)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep.PairSupport
