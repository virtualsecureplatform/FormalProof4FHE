import FormalProof4FHE.LWE.GSWOneCircularNativeSpanApproxRank

/-! # Local response terms multiplied by arbitrary message parities -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open Switch.Slice (coefficient)
variable {n : ℕ}

def LocalOn (T : Finset (Fin n)) (f : Bits n → ℝ) :=
  ∀ s t, (∀ i ∈ T, s i = t i) → f s = f t

theorem local_zero (f : Bits n → ℝ) {T : Finset (Fin n)} (hf : LocalOn T f)
    (z : Bits n) (h : T.card < (support z).card) : coefficient f z = 0 := by
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp (mt Finset.card_le_card (not_le.mpr h))
  have hz : z i = true := (Finset.mem_filter.mp hi).2
  have he (s : Bits n) : f (Prediction.toggle i s) = f s := by
    apply hf
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi' hj
    simp [Prediction.toggle,hji]
  have neg (s : Bits n) : Parity.walsh z (Prediction.toggle i s) = -Parity.walsh z s := by
    unfold Parity.walsh
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j ↦ Parity.bitSign (z j && s j)) (Finset.mem_univ i)]
    have hp : (∏ j ∈ Finset.univ.erase i, Parity.bitSign (z j && Prediction.toggle i s j)) =
        ∏ j ∈ Finset.univ.erase i, Parity.bitSign (z j && s j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Prediction.toggle,(Finset.mem_erase.mp hj).1]
    rw [hp]
    cases hs : s i <;> simp [Prediction.toggle,hz,hs,Parity.bitSign]
  let g := fun s ↦ (Parity.walsh z s : ℝ) * f s
  have ht : (𝔼 s, -g s) = 𝔼 s, g s := by
    refine Fintype.expect_equiv (Prediction.toggle i) _ _ fun s ↦ ?_
    simp [g,he,neg]
  rw [Finset.expect_neg_distrib] at ht
  change (𝔼 s, g s) = 0
  linarith

theorem coefficient_shift (z w : Bits n) (f : Bits n → ℝ) :
    coefficient (fun s ↦ (Parity.walsh z s : ℝ) * f s) w =
      coefficient f (Parity.combine z w) := by
  apply Finset.expect_congr rfl
  intro s _
  rw [← mul_assoc,← Int.cast_mul]
  have h : Parity.walsh w s * Parity.walsh z s = Parity.walsh (Parity.combine z w) s := by
    unfold Parity.walsh
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold Parity.combine
    cases z i <;> cases w i <;> cases s i <;> rfl
  rw [h]

def nearSet (Z : Finset (Bits n)) (r : ℕ) :=
  Z.biUnion fun z ↦ (Finset.univ.filter fun w : Bits n ↦ (support w).card ≤ r).image
    (Parity.flipBy z)

theorem near (Z : Finset (Bits n)) (z : Bits n) (hz : z ∈ Z) (r : ℕ) (w : Bits n)
    (h : (support (Parity.combine z w)).card ≤ r) : w ∈ nearSet Z r := by
  apply Finset.mem_biUnion.mpr
  exact ⟨z,hz,Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
    (Parity.flipBy z).apply_symm_apply w⟩⟩

/-- Real linear combinations of arbitrary local tests multiplied by chosen parities. -/
inductive LocalSum (Z : Finset (Bits n)) (r : ℕ) : (Bits n → ℝ) → Prop where
  | term (z : Bits n) (hz : z ∈ Z) (T : Finset (Fin n)) (ht : T.card ≤ r) (f : Bits n → ℝ)
      (hf : LocalOn T f) : LocalSum Z r (fun s ↦ (Parity.walsh z s : ℝ) * f s)
  | zero : LocalSum Z r (fun _ ↦ 0)
  | add (f g : Bits n → ℝ) (hf : LocalSum Z r f) (hg : LocalSum Z r g) :
      LocalSum Z r (fun s ↦ f s + g s)

theorem local_spectrum {Z : Finset (Bits n)} {r : ℕ} {f : Bits n → ℝ}
    (h : LocalSum Z r f) (w : Bits n) (hw : w ∉ nearSet Z r) : coefficient f w = 0 := by
  induction h with
  | term z hz T ht f hf =>
    rw [coefficient_shift]
    exact local_zero f hf _ (lt_of_le_of_lt ht (lt_of_not_ge (mt (near Z z hz r w) hw)))
  | zero => simp [coefficient]
  | add f g _ _ ih jh =>
    unfold coefficient at *
    rw [show (fun t ↦ (Parity.walsh w t : ℝ) * (f t + g t)) =
      (fun t ↦ (Parity.walsh w t : ℝ) * f t + (Parity.walsh w t : ℝ) * g t) by
        funext; rw [mul_add],Finset.expect_add_distrib,ih,jh,add_zero]

/-- Squaring avoids any rounding convention for the edge of a layer. -/
def Radius (n b r : ℕ) := 2*r ≤ n ∧ 2*n*b ≤ (n - 2*r)^2

theorem small_support {b r : ℕ} (h : Radius n b r) (z : Bits n)
    (hz : (support z).card ≤ r) : z ∉ band n b := by
  rw [in_band,not_lt]
  have he : 2 * (n:ℝ) * b ≤ ((n - 2*r : ℕ) : ℝ)^2 := by exact_mod_cast h.2
  refine he.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  rw [Nat.cast_sub h.1,Nat.cast_mul,Nat.cast_ofNat]
  gcongr

theorem near_count (Z : Finset (Bits n)) {b r : ℕ} (hn : 0 < n) (h : Radius n b r) :
    (nearSet Z r).card * 2^b ≤ Z.card * (2 * 2^n) := by
  let A := Finset.univ.filter fun z : Bits n ↦ (support z).card ≤ r
  have ha : A.card ≤ ((band n b)ᶜ).card := Finset.card_le_card fun z hz ↦
    Finset.mem_compl.mpr (small_support h z (Finset.mem_filter.mp hz).2)
  have hh : (nearSet Z r).card ≤ Z.card * ((band n b)ᶜ).card := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ ↦ Finset.card_image_le.trans ha)
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (band_count n b hn)

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

open Switch.Slice (coefficient)
local notation "Sets" => Bits (dimension k) → Finset (Bits (dimension k))

local notation "FieldTable" => Bits (dimension k) → (Fin (dimension k) → HelperEntropy.Image k) →
  HelperEntropy.Image k → ℝ

local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "U" => ZMod (padding k)
local notation "m" => count (atRoot k) + count (atRoot k)

theorem near_budget (Z : Finset (Bits N)) (a r : ℕ) (hZ : Z.card ≤ 2^a)
    (h : Radius N (reserve k + a + 2) r) :
    4 * (nearSet Z r).card ≤ NativeHints.budget k := by
  have hn : 0 < N := by rw [dim_formula]; positivity
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(reserve k + a + 2) by positivity)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ ((near_count Z hn h).trans
    (Nat.mul_le_mul_right _ hZ))).trans ?_
  rw [NativeHints.budget,show 4 = 2^2 by decide,← pow_succ',← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold remaining reserve
  omega

def LocalApprox (d : offer) (η : ℝ) :=
  ∃ (Z : Finset (Bits N)) (a r : ℕ) (B : Scores),
    Z.card ≤ 2^a ∧ Radius N (reserve k + a + 2) r ∧
      (∀ X, LocalSum Z r (B X)) ∧ (∀ X t, |B X t| ≤ 2) ∧ Approximates k d B η

theorem local_close (hk : atRoot k ≤ k) (d : offer) {η : ℝ}
    (h : LocalApprox k d η) : Close k hk d (η + η) := by
  obtain ⟨Z,a,r,B,hZ,hr,hB,hu,he⟩ := h
  let K := projection fun _ ↦ nearSet Z r
  refine close_of_projection k hk d B K hu ?_ ?_ he
  · unfold K
    rw [projection_mass,Finset.expect_const Finset.univ_nonempty]
    norm_num
    exact_mod_cast near_budget k Z a r hZ hr
  intro X t
  unfold K
  rw [← sub_eq_zero,projection_residual (fun _ ↦ nearSet Z r)]
  exact Finset.sum_eq_zero fun w hw ↦ by
    rw [local_spectrum (hB X) w (Finset.mem_compl.mp hw),mul_zero]

theorem local_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, LocalApprox i (d i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (conditionalGap i (d i))) := by
  apply conditional_secure hl P d hd _ (negligible_ofReal_add hη hη)
  exact h.mono fun i hi ht ↦ local_close i ht (d i) hi

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
