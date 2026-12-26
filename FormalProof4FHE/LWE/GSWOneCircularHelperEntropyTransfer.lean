import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyGates
import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFloodFamily

/-! # Negligible cost of expanding masks and lifting errors -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Index" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "Small" => modulus (atRoot k)
local notation "M" => (count (atRoot k)+count (atRoot k))

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

noncomputable def displacement (k : ℕ) :=
  magnitude (dimension k) (count (atRoot k) + count (atRoot k)) (padding k)
    (narrowPrecision (atRoot k))

noncomputable def price : Polynomial ℕ :=
  size + (rowPolynomial + rowPolynomial) * (size * (Polynomial.X+1)^4)

theorem displacement_le (h : Index ≤ k) :
    displacement k ≤ (price.eval k + 1) * (narrowPrecision k + GSWOneCircular.weight k) := by
  have hp : padding k ≤ GSWOneCircular.weight k := by
    have hw : 2*scale k ≤ width Index := by
      have := square_bound k
      exact le_trans (by unfold scale; omega : 2*scale k ≤ Index^2)
        (Nat.pow_le_pow_left (Nat.le_succ _) 2)
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hw _)
  have hc : count Index ≤ count k := by
    simpa only [rowPolynomial_eval] using poly_mono rowPolynomial h
  have hb : narrowPrecision Index ≤ narrowPrecision k :=
    Nat.pow_le_pow_left (Nat.succ_le_succ h) _
  refine le_trans ?_ (Nat.mul_le_mul (Nat.le_succ _)
    (Nat.le_add_left (GSWOneCircular.weight k) (narrowPrecision k)))
  rw [displacement,magnitude,mul_comm (padding k),← add_mul]
  apply Nat.mul_le_mul _ hp
  simp only [price,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add hc hc)
    (Nat.mul_le_mul_left _ hb)) _

noncomputable def charge (k : ℕ) :=
  Reduction.loss (count k) (wideRadius k) (retries k) (displacement k)

theorem charge_small : negligible (fun j ↦ ENNReal.ofReal (charge j)) := by
  let f (j : ℕ) := if atRoot j ≤ j then displacement j else 0
  have hb (j : ℕ) : f j ≤ (price.eval j + 1) * (narrowPrecision j + GSWOneCircular.weight j) := by
    unfold f
    split
    · exact displacement_le j (by assumption)
    · exact Nat.zero_le _
  refine negligible_of_eventuallyLE ?_ (Mask.Transport.Flood.loss_negligible f price hb)
  filter_upwards [smaller] with j hj
  simp only [f,charge,ite_eq_left hj,le_refl]

noncomputable def hashLoss (k : ℕ) :=
  Recycle.cost (count (atRoot k)+count (atRoot k)) (count k)
    (modulus (atRoot k) ^ dimension k : ℕ)

theorem hash_price : hashLoss k ≤ ((count k : ℕ) : ℝ) * (1/2:ℝ)^Index := by
  have hx := square_bound k
  have ht : k+1 ≤ (Index+1)^2 :=
    le_trans (by omega : k+1 ≤ Index^2) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have hb : (Small^N : ℕ) * 2^(2*Index) ≤ 2^M := by
    rw [show Small = 2^width Index by unfold modulus; rfl,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) ((Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.le_succ _)) le_rfl).trans (Amplify.capacity k ht))
  have he : ((Small^N : ℕ):ℝ) * (2:ℝ)^(2*Index) ≤ 2^M := by exact_mod_cast hb
  unfold hashLoss Recycle.cost
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm Index 2,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact he

theorem hash_small : negligible (fun j ↦ ENNReal.ofReal (hashLoss j)) := by
  refine negligible_of_le ?_ (scaled rowPolynomial
    (index_negligible DiscreteGaussianTail.half_pow_negligible))
  intro j
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal (hash_price j)

/-! ## Linear compression for relations involving the binary secret -/

abbrev Observation (i : ℕ) :=
  BatchTranscript (ZMod (modulus i)) (dimension i) (count i)
abbrev Test (i : ℕ) := Bits (dimension i) → Observation i → Bool
abbrev signals (i : ℕ) := batch (modulus i) (dimension i) (count i) (width i)

def Fits (i : ℕ) (F : Test i) (b : ℕ) : Prop := ∀ s, Builds (signals i) {F s} b

noncomputable def model (hk : Index ≤ k) (F : Test k) : ℝ :=
  benchmark (modulus_split k hk) D M (fresh k) (narrow Index) F

theorem compare_model (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (F : Test i), Fits i F (J.eval i) →
        score (fresh i) F ≤ model i hk F + ε i := by
  obtain ⟨δ,hδ,hd⟩ := row_bound hl J
  have he : negligible (fun j ↦ ENNReal.ofReal ((dimension j : ℝ) * δ j)) := by
    simpa only [size_eq] using scaled size hδ
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add charge_small he) hash_small,?_⟩
  filter_upwards [hd] with i hi
  intro hk F hf
  have : NeZero (dimension i) := ⟨by have := dimension_ge i; omega⟩
  have hb := finite_average (modulus_split i hk) (wideRadius i) (retries i)
    (narrowPrecision (atRoot i)) (narrow (atRoot i)) (narrow_support_bound (atRoot i))
    (hi F hf)
  simpa only [model,fresh,charge,displacement,hashLoss,add_assoc] using hb

/-- This theorem compares complete ordinary batches. No secret-dependent
input is supplied to the circuit used in the binary LWE assumption. -/
theorem transfer (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (F : Test i) (p : ℝ), Fits i F (J.eval i) →
        ImageBound (modulus (atRoot i)) (dimension (atRoot i)) F p →
        score (fresh i) F ≤ p + ε i := by
  obtain ⟨δ,hδ,hd⟩ := compare_model hl J
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd,smaller] with i hi hk
  intro F p hf hp
  refine (hi hk F hf).trans (add_le_add ?_ le_rfl)
  exact Finset.expect_le Finset.univ_nonempty fun c _ ↦
    Finset.expect_le Finset.univ_nonempty fun h _ ↦
      ideal_bound (modulus_split i hk) _ _ hp c h

noncomputable def accepted {n q m : ℕ}
    (F : Bits n → BatchTranscript (ZMod q) n m → Bool) (X : BatchTranscript (ZMod q) n m) :=
  Finset.univ.filter fun s ↦ F s X = true

theorem count_image {n q m v d b : ℕ} [NeZero v]
    {F : Bits n → BatchTranscript (ZMod q) n m → Bool}
    (h : ∀ X, (accepted F X).card ≤ b) :
    ImageBound v d F (((v^d * b:ℕ):ℝ) / 2^n) := by
  intro C g
  let U := Finset.univ.biUnion fun z ↦ accepted F (g z)
  let S := Finset.univ.filter fun s ↦ F s (g (binaryEmbed s ᵥ* C)) = true
  have hs : S ⊆ U := by
    intro s hs
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2⟩⟩
  have hu : U.card ≤ v^d*b := by
    refine Finset.card_biUnion_le.trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      ZMod.card,smul_eq_mul] using Finset.sum_le_sum
        (fun z (_ : z ∈ Finset.univ) ↦ h (g z))
  rw [Fintype.expect_eq_sum_div_card]
  have he (P : Bits n → Prop) :
      (∑ s : Bits n, flag (P s)) = ((Finset.univ.filter P).card : ℝ) := by
    simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine le_trans ?_ ((Finset.card_le_card hs).trans hu)
  apply Finset.card_le_card
  intro s hs'
  simpa [S] using hs'

def remaining (i : ℕ) :=
  dimension i - (width (atRoot i) * dimension (atRoot i) + i)

theorem root_upper (i : ℕ) : (atRoot i + 1)^2 ≤ 36*(i+1) := by
  have hs : (Nat.sqrt i + 1)^2 ≤ 4*(i+1) := by
    have := Nat.le_sqrt.mp (le_refl (Nat.sqrt i))
    nlinarith
  have hr : atRoot i + 1 ≤ 3*(Nat.sqrt i + 1) := by unfold atRoot; omega
  refine (Nat.pow_le_pow_left hr 2).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ hs).trans (by ring_nf; exact le_rfl)

theorem projection_le (i : ℕ) :
    width (atRoot i) * dimension (atRoot i) + (2*i+1) ≤ (2*36^4+1)*(i+1)^4 := by
  have hw := HelperEntropy.root_upper i
  rw [dim_formula]
  unfold width scale
  calc
    _ = 2*(atRoot i+1)^7 + (2*i+1) := by ring
    _ ≤ 2*((atRoot i+1)^2)^4 + (i+1)^4 := by
      rw [← pow_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
        (le_trans (by nlinarith : 2*i+1 ≤ (i+1)^2)
          (Nat.pow_le_pow_right (by omega) (by decide)))
    _ ≤ 2*(36*(i+1))^4 + (i+1)^4 := by gcongr
    _ = (2*36^4+1)*(i+1)^4 := by ring

theorem projection_space (b : ℕ) : ∀ᶠ i in atTop,
    b * (width (atRoot i) * dimension (atRoot i) + (2*i+1)) ≤ (i+1)^5 := by
  filter_upwards [eventually_ge_atTop (b*(2*36^4+1))] with i hi
  refine (Nat.mul_le_mul_left b (projection_le i)).trans ?_
  rw [← mul_assoc,show (i+1)^5 = (i+1)*(i+1)^4 by ring]
  exact Nat.mul_le_mul_right _ (by omega)

theorem half_space : ∀ᶠ i in atTop,
    width (atRoot i) * dimension (atRoot i) + (2*i+1) ≤ (i+1)^5 := by
  simpa only [one_mul] using projection_space 1

theorem space : ∀ᶠ i in atTop, (i+1)^5 ≤ remaining i := by
  filter_upwards [half_space] with i hi
  rw [remaining,dim_formula]
  omega

theorem counting_bound (h : (k+1)^5 ≤ remaining k) {F : Test k}
    (hs : ∀ X, (accepted F X).card ≤ 2^(remaining k)) :
    ImageBound Small D F ((1/2:ℝ)^k) := by
  have hb : (Small^D * 2^remaining k:ℕ) * 2^k ≤ 2^N := by
    rw [show Small = 2^width Index by unfold modulus; rfl,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hp : 0 < (k+1)^5 := by positivity
    unfold remaining at *
    omega
  intro C g
  refine (count_image hs C g).trans ?_
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hb

/-- An efficient test that is true for at most 2^remaining secrets
on each input has negligible score on the matching secret and batch. -/
theorem sparse (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : Test i, Fits i F (J.eval i) →
        (∀ X, (accepted F X).card ≤ 2^(remaining i)) → score (fresh i) F ≤ ε i := by
  obtain ⟨δ,hδ,hd⟩ := transfer hl J
  refine ⟨_,negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hδ,?_⟩
  filter_upwards [hd,space] with i hi hs
  exact fun _ hf hx ↦ hi _ _ hf (counting_bound i hs hx)

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
