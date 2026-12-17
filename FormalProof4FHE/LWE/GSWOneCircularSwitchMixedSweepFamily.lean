import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedSweep
import FormalProof4FHE.LWE.GSWOneCircularReorderThreshold

/-! # Aggregate cancellation through any fixed multiple of the dimension ratio -/

open OracleComp Filter
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters

def widthAt (c N : ℕ) := N / (54*c)
def repeats (c : ℕ) := 2*c*(54*c)
def bits (m : ℕ) := Nat.log 2 ((m+1)*2) + 1
def rounds (c m : ℕ) := repeats c * bits m

theorem enough {c N : ℕ} (hc : 0 < c) (hn : 54*c ≤ N) (m : ℕ) :
    0 < widthAt c N ∧ 0 < rounds c m ∧
    c*N*bits m ≤ rounds c m * widthAt c N := by
  have hu : 0 < widthAt c N := Nat.div_pos hn (by positivity)
  have hh : N < (widthAt c N + 1) * (54*c) := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.lt_succ_self _
  have hx : N ≤ 2 * (54*c) * widthAt c N := by
    nlinarith [Nat.mul_le_mul_left (54*c) hu]
  refine ⟨hu,by unfold rounds repeats bits; positivity,?_⟩
  calc
    _ ≤ c*(2*(54*c)*widthAt c N)*bits m := by gcongr
    _ = _ := by unfold rounds repeats; ring

theorem mass {c N : ℕ} (hc : 0 < c) (hn : 54*c ≤ N) (m : ℕ) :
    ((m+1)*2)^(c*N) ≤ 2^(rounds c m * widthAt c N) := by
  have hh : (m+1)*2 ≤ 2^bits m := (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
  refine (Nat.pow_le_pow_left hh _).trans ?_
  rw [← pow_mul,Nat.mul_comm (bits m)]
  exact Nat.pow_le_pow_right (by decide) (enough hc hn m).2.2

theorem ratio {N d n : ℕ} (hd : 0 < d) (h : d ≤ n) (hn : N*d ≤ n) :
    N^2 * d.choose 2 ≤ n.choose 2 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < d^2)
  rw [← mul_assoc,← mul_pow,mul_comm d N]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)).trans (Circuit.scaled_choose h 2)

theorem small {c k d N : ℕ} (hd : 0 < d) (h : d ≤ dimension k) (hn : N*d ≤ dimension k)
    (C : Columns k) (hc : C.card ≤ c*N) :
    54 * (widthAt c N : ℝ) * rate (groups k) d C ≤ 1 := by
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
  refine (mul_le_mul_of_nonneg_left (sparse _ _ h C) (by positivity)).trans ?_
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ hx).trans (ratio hd h hn)

noncomputable def loss (c : ℕ) : Polynomial ℕ :=
  (2*((rowPolynomial+1)*2))^(2*repeats c)

theorem loss_bound (c k : ℕ) :
    4^rounds c (Security.count k) ≤ (loss c).eval k := by
  have hi (m : ℕ) : 2^bits m ≤ 2*((m+1)*2) := by
    rw [bits,pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by positivity))
  simp only [loss,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_add,Polynomial.eval_one,rowPolynomial_eval]
  change 4^rounds c (Security.count k) ≤ (2*((Security.count k+1)*2))^(2*repeats c)
  rw [show 4^rounds c (Security.count k) =
      (2^bits (Security.count k))^(2*repeats c) by
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul]
    unfold rounds
    congr 1
    ring]
  exact Nat.pow_le_pow_left (hi _) _

variable {P : Polynomial ℕ} {r N : ℕ → ℕ} (A : ∀ k, ViewObserver k)

theorem erased (hl : Hard r) (hd : Small A P) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k S, S ∈ Interaction.layer (dimension k) (r k) → ∀ C : Columns k,
        Disjoint C (groups k S) → |retained A k C| ≤ b k := by
  obtain ⟨b,hb,h⟩ := uniform_menu P 1 hl
  refine ⟨b,hb,fun k ↦ ?_⟩
  intro S hs C hc
  have hs' : r k ≤ S.card := (Finset.mem_powersetCard.mp hs).2.ge
  let e := Interaction.layout hs'
  have hu : covers (native k) (publicSamples k) e Cᶜ := by
    intro c hnc
    apply covers_group _ _ hs'
    exact Finset.disjoint_left.mp hc (by simpa using hnc)
  have hh : Controlled (native k) (publicSamples k) e (fresh k) (A k) (b k) := by
    intro a u
    exact h k _ (hd k) e (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)
  have hx (u : Bits (dimension k)) : Parity.combine u Parity.emptyBits = u := by
    funext i; simp [Parity.combine,Parity.emptyBits]
  unfold retained
  refine (Finset.abs_expect_le _ _).trans ?_
  simpa only [hx] using arbitrary _ _ e _ _ hh _ hu Parity.emptyBits


noncomputable def tail (r N : ℕ → ℕ) (c k : ℕ) :=
  above (groups k) (retained A k) (r k) (widthAt c (N k))
    (rounds c (Security.count k)) (c*N k)

theorem approximation (hl : Hard r) (hd : Small A P)
    (hn : ∀ᶠ k in atTop, 0 < r k ∧ k+1 ≤ N k ∧ N k * r k ≤ dimension k)
    {c : ℕ} (hc : 0 < c) :
    negligible (fun k ↦ ENNReal.ofReal |retained A k Finset.univ - tail A r N c k|) := by
  obtain ⟨b,hb,h⟩ := erased A hl hd
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul
    (negligible_ofReal_add hb DiscreteGaussianTail.half_pow_negligible) (loss c))
  filter_upwards [hn,eventually_ge_atTop (54*c)] with k hk hk'
  obtain ⟨hr,hN,hfit⟩ := hk
  have hdim : r k ≤ dimension k :=
    (Nat.le_mul_of_pos_left (r k) (by omega : 0 < N k)).trans hfit
  have hpos : 54*c ≤ N k := by omega
  obtain ⟨hu,ht,hex⟩ := enough hc hpos (Security.count k)
  have hx : k ≤ rounds c (Security.count k) * widthAt c (N k) :=
    (Nat.le_succ k).trans (hN.trans ((Nat.le_mul_of_pos_left _ hc).trans
      ((Nat.le_mul_of_pos_right _ (by unfold bits; positivity)).trans hex)))
  have hf : (Interaction.layer (dimension k) (r k)).Nonempty := by
    rw [← Finset.card_pos,Interaction.count]
    exact Nat.choose_pos hdim
  obtain ⟨S,hS⟩ := hf
  have hb0 := (abs_nonneg _).trans (h k S hS ∅ (by simp))
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hm : (4:ℝ)^rounds c (Security.count k) ≤ ((loss c).eval k : ℕ) := by
    exact_mod_cast loss_bound c k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity :
    0 ≤ b k + (1/2:ℝ)^k))
  rw [mul_add]
  have he := remove (groups k) (retained A k) hu ht (bounded A k)
    (mass hc hpos _) (small hr hdim hfit)
  exact (abs_sub_le _ _ _).trans (add_le_add
    (close _ _ hb0 hdim (h k) _ _) (he.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hx)
        (by positivity))))

theorem circular_iff (hl : Hard r) (hd : Small A P)
    (hn : ∀ᶠ k in atTop, 0 < r k ∧ k+1 ≤ N k ∧ N k * r k ≤ dimension k)
    {c : ℕ} (hc : 0 < c) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |tail A r N c k|) := by
  have he (k : ℕ) :
      abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k) -
        |tail A r N c k|) ≤ |retained A k Finset.univ - tail A r N c k| := by
    rw [full]
    exact abs_abs_sub_abs_le _ _
  constructor <;> intro hh <;>
    refine negligible_of_le ?_ (negligible_ofReal_add hh (approximation A hl hd hn hc)) <;>
    intro k <;> apply ENNReal.ofReal_le_ofReal <;>
    linarith [(abs_le.mp (he k)).1,(abs_le.mp (he k)).2]

theorem quadratic (hl : Hard cubic) (hd : Small A P) {c : ℕ} (hc : 0 < c) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |tail A cubic Grid.size c k|) := by
  refine circular_iff A hl hd (Eventually.of_forall fun k ↦ ?_) hc
  have hh : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
  unfold cubic Grid.size
  refine ⟨by positivity,by nlinarith,?_⟩
  rw [← pow_add,show 2+3=5 by decide,hh]
  omega

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep
