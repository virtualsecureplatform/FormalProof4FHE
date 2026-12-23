import FormalProof4FHE.LWE.GSWOneCircularSwitchSphereFamily

/-! # Near-central layers of offsets for the genuine stored-key response -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Sphere
open Restriction Prediction Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

/-- Moving s positions from the center costs at most s²/m of the central mass. -/
theorem deviation (m s : ℕ) (hs : s ≤ m) :
    m * Nat.centralBinom m ≤ m * (2*m).choose (m-s) + s^2 * Nat.centralBinom m := by
  induction s with
  | zero => simp [Nat.centralBinom]
  | succ s ih =>
    have he := Nat.choose_succ_right_eq (2*m) (m-(s+1))
    rw [show m-(s+1)+1 = m-s by omega,show 2*m-(m-(s+1)) = m+(s+1) by omega] at he
    have hm : (2*m).choose (m-s) * m =
        (2*m).choose (m-(s+1)) * (m+(s+1)) + (2*m).choose (m-s) * s := by
      rw [← he,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have h1 := Nat.mul_le_mul_right s (Nat.choose_le_centralBinom (m-s) m)
    have h2 := Nat.mul_le_mul_right (s+1) (Nat.choose_le_centralBinom (m-(s+1)) m)
    linarith [ih (by omega)]

theorem band {n d m s : ℕ} {F : Bits n → ℝ} {b : ℝ} (h : smallOn d b F)
    (hd : d ≤ 2*m) (hn : 2*m ≤ n) (hm : 4 ≤ m) (hs : 2*s^2 ≤ m) :
    average (fun t ↦ |F t|) (m-s) ≤ n * b := by
  have hsm : s ≤ m := by nlinarith
  have hp : 0 < ((2*m).choose (m-s) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m-s ≤ 2*m)
  have hb0 : 0 ≤ b := by
    have hh := h (Prefix.splitAt (show d ≤ n by omega)) Parity.emptyBits
    exact (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans hh
  have hx : 2^(2*m) ≤ (2*m).choose (m-s) * n := by
    rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
    have ha := Nat.mul_le_mul_right (Nat.centralBinom m) hs
    have hc := Nat.mul_le_mul_left ((2*m).choose (m-s)) hn
    linarith [deviation m s hsm,Nat.four_pow_lt_mul_centralBinom m hm]
  apply le_of_mul_le_mul_left _ hp
  refine (mass h hd hn (by omega : m-s ≤ 2*m)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hb0

variable {r : ℕ → ℕ} {P : Polynomial ℕ}

/-- The anchor and the center may be chosen after fixing the observer. -/
theorem anchored (hl : Hard r) (P : Polynomial ℕ) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k m s, r k ≤ 2*m → 2*m ≤ dimension k → 4 ≤ m → 2*s^2 ≤ m →
      ∀ D : ViewObserver k, Within P k D → ∀ t c,
        average (fun x ↦ |shifted (native k) (publicSamples k) (wideRadius k) (retries k)
          D (Parity.combine t (Parity.combine c x)) (Parity.combine c x)|) (m-s) ≤ b k := by
  obtain ⟨b,hb,h⟩ := uniform_menu P 1 hl
  refine ⟨fun k ↦ (dimension k : ℝ) * b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hb Flip.Original.size)
    intro k
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Flip.Original.size_eq]
  intro k m s hd hn hm hs D hD t c
  have hc : ∀ e : LayoutAt r k,
      Controlled (native k) (publicSamples k) e (fresh k) D (b k) := by
    intro e a u
    exact h k _ hD e (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)
  exact band (Flux.shift (signal_faces _ _ _ _ _ hc t) c) hd hn hm hs

theorem closer (hl : Hard r) (D : ∀ k, ViewObserver k) (hD : Small D P) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k m s, r k ≤ 2*m → 2*m ≤ dimension k → 4 ≤ m → 2*s^2 ≤ m →
        average (fun x ↦ |profile D k x|) (m-s) ≤ b k := by
  obtain ⟨b,hb,h⟩ := anchored hl P
  refine ⟨b,hb,fun k m s hd hn hm hs ↦ ?_⟩
  have he (x : Bits (dimension k)) : profile D k x =
      𝔼 t, shifted (native k) (publicSamples k) (wideRadius k) (retries k) (D k)
        (Parity.combine t x) x := by
    symm
    refine Fintype.expect_equiv (Parity.flipBy x) _ _ fun t ↦ ?_
    have hx : Parity.flipBy x t = Parity.combine t x := by
      funext i; simp [Parity.flipBy,Parity.combine,Bool.xor_comm]
    rw [hx]
  simp_rw [he]
  unfold average Interaction.mean
  refine le_trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun _ _ ↦ Finset.abs_expect_le _ _) (Nat.cast_nonneg _)) ?_
  rw [← Finset.expect_sum_comm,Finset.expect_div]
  refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_
  have hz (x : Bits (dimension k)) : Parity.combine Parity.emptyBits x = x := by
    funext i
    simp [Parity.combine,Parity.emptyBits]
  simpa only [hz,average,Interaction.mean] using h k m s hd hn hm hs (D k) (hD k) t Parity.emptyBits

def cutoff (k : ℕ) := radius k - Nat.sqrt (radius k / 2)

theorem circular_iff_short (hl : Hard cubic) (D : ∀ k, ViewObserver k) (hD : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (prefixGap D k (cutoff k))) := by
  obtain ⟨b,hb,h⟩ := closer hl D hD
  have he (k : ℕ) (hk : 1 ≤ k) :
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        prefixGap D k (cutoff k)| ≤ b k := by
    refine (distance_at D k _).trans ?_
    have hf := fits k hk
    have hr : 2 * radius k ≤ dimension k := by
      have hn : dimension k = 2 * (k+1)^5 := by
        simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
          RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
      have h2 : (k+1)^3 ≤ (k+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
      unfold radius cubic
      omega
    apply h k (radius k) (Nat.sqrt (radius k / 2)) (by omega) hr (by omega)
    have hs := Nat.sqrt_le (radius k / 2)
    rw [sq]
    omega
  constructor <;> intro hh <;>
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hh hb) <;>
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  all_goals
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (he k hk)).1,(abs_le.mp (he k hk)).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Sphere
