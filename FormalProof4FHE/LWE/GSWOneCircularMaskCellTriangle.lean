import FormalProof4FHE.LWE.GSWOneCircularMaskCellDimension
import FormalProof4FHE.LWE.GSWOneCircularCoreFamily

/-! # A single narrow LWE challenge with only one triangle as auxiliary input -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Recycle Reduction

variable {q d m : ℕ} [NeZero q]
  (F : Target q d m) (R rounds : ℕ) (s : Bits d) (c : Fin m)
local notation "Batch" => BatchTranscript (ZMod q) d m

def column (u : Vec q d) : Masks q d m := fun i j ↦ if j = c then u i else 0

def unitAt (t : ZMod q) : Vec q m := fun j ↦ if j = c then t else 0

def inject (u : Vec q d) (v : ZMod q) (X : Batch) : Batch :=
  (X.1 + column c u,X.2 + unitAt c v)

omit [NeZero q] in
theorem product (u : Vec q d) :
    vecMul (binaryEmbed s) (column c u) = unitAt c (dotProduct (binaryEmbed s) u) := by
  funext j
  by_cases h : j = c <;> simp [vecMul,column,dotProduct,unitAt,h]

theorem insert_law (u : Vec q d) (t : ZMod q) :
    evalDist (inject c u (dotProduct (binaryEmbed s) u + t) <$> Reduction.draw F R rounds s 0) =
      evalDist (Reduction.draw F R rounds s (unitAt c t)) := by
  simp only [Reduction.draw,map_eq_bind_pure_comp,bind_assoc,pure_bind]
  let E := Equiv.addRight (column c u)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have ha (x : ZMod q) : unitAt c (x+t) = unitAt c x + unitAt c t := by
    funext j
    by_cases h : j = c <;> simp [unitAt,h]
  simp only [show E A = A + column c u from rfl,emit,inject,vecMul_add,product,ha,zero_add,Function.comp_def]
  congr 3
  abel

theorem noise_cost (u : Vec q d) (t : ZMod q) (B : ℕ)
    (ht : (LatticeCrypto.centeredRepr t).natAbs ≤ B) :
    tvDist (inject c u (dotProduct (binaryEmbed s) u + t) <$> Reduction.draw F R rounds s 0)
      (Reduction.draw F R rounds s 0) ≤ loss m R rounds B := by
  unfold tvDist
  rw [insert_law]
  unfold Reduction.draw
  simp only [zero_add]
  apply tvDist_bind_left_le_const
  intro A _
  have hi := FiniteProduct.tvDist_add_fin_mOfFn_le_sum m
    (UniformInterval.sample q R rounds) (unitAt c t)
  have hd := (tvDist_map_le (emit F s A) _ _).trans hi
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hd
  refine hd.trans ?_
  unfold loss
  refine le_trans (b := ∑ _ : Fin m, ((B : ℝ) / (2 * R + 1) + 2 * (1 / 2 : ℝ) ^ rounds)) ?_
    (by simp [mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hb : (LatticeCrypto.centeredRepr (unitAt c t i)).natAbs ≤ B := by
    by_cases h : i = c
    · simpa [unitAt,h] using ht
    simp [unitAt,h,LatticeCrypto.centeredRepr]
  gcongr

variable {n l : ℕ} (e : Fin d ⊕ Fin l ≃ Fin n) (a : ℕ)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
local notation "M" => errorCount g n p
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d M
local notation "Tri" => BatchTranscript (ZMod q) d N
local notation "Wide" => UniformInterval.sample q R rounds
local notation "C" => Core.compiler e a g p

def triangle (d : ℕ) (x : Bits d) : ProbComp (BatchTranscript (ZMod q) d (d.choose 2)) := do
  let f ← ProbComp.sampleIID (d.choose 2) χ
  let A ← $ᵗ Table (Vec q d) (d.choose 2)
  pure (encode (binaryEmbed x) A (f + Triangle.signal (q := q) a x))

noncomputable def error (E : ℕ) :=
  loss M R rounds (N*(E+2^a) + 2^a) + Recycle.cost N M (Fintype.card (Vec q d))

theorem fixed (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T) :
    tvDist (triangle a χ d s >>= generate C R rounds)
      (Reduction.draw (internal e g p) R rounds s 0) ≤ error (d := d) (n := n) R rounds a g p E := by
  simp only [triangle,bind_assoc,pure_bind]
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID N χ) (by simp)]
  apply tvDist_bind_left_le_const
  intro f hf
  have hs' (i : Triangle.Index d) := hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
    _ _ f hf i)
  exact real_le C (internal e g p) R rounds s _ _ _ (Triangle.small a s f E hs')
    (fun A ↦ Core.compile_bound e s a g p f A T hb hs (fun i ↦ (hs' i).trans he))

variable (i : Fin (errorCount g n p))

/-- The auxiliary table is sampled independently of the challenge coins given s. -/
def joint (uniform : Bool) : ProbComp (Vec q d × ZMod q × Tri) := do
  let x ← $ᵗ Bits d
  let u ← $ᵗ Vec q d
  let v ← if uniform then ($ᵗ ZMod q) else (fun t ↦ dotProduct (binaryEmbed x) u + t) <$> χ
  let Y ← triangle a χ d x
  pure (u,v,Y)

def compile (W : Vec q d × ZMod q × Tri) : ProbComp Raw :=
  inject i W.1 W.2.1 <$> generate C R rounds W.2.2

noncomputable def budget (E : ℕ) :=
  error (n := n) (d := d) R rounds a g p E + loss M R rounds E

theorem distance (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T) :
    tvDist (joint a χ false >>= compile R rounds e a g p i) (source Wide g p e) ≤
      budget (n := n) (d := d) R rounds a g p E := by
  have heq : source Wide g p e = Core.block e g p R rounds := by
    simp only [source,Core.block,Reduction.draw,emit,zero_add]
  rw [heq]
  simp only [joint,Core.block,Bool.false_eq_true,ite_false,bind_assoc,pure_bind,
    map_eq_bind_pure_comp,Function.comp_def]
  apply tvDist_bind_left_le_const'
  intro x
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec q d) (by simp)]
  apply tvDist_bind_left_le_const
  intro u _
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero χ (by simp)]
  apply tvDist_bind_left_le_const
  intro t ht
  let I := inject i u (dotProduct (binaryEmbed x) u + t)
  refine (tvDist_triangle _ (I <$> Reduction.draw (internal e g p) R rounds x 0) _).trans
    (add_le_add ?_ (noise_cost _ _ _ _ _ _ _ E (hχ t ht)))
  have ha := (tvDist_map_le I _ _).trans (fixed R rounds x e a g p χ T E hb hs hχ he)
  simpa only [I,compile,map_eq_bind_pure_comp,Function.comp_def,bind_assoc] using ha

theorem cancel (v : ZMod q) (K : Raw → ProbComp Bool) :
    score (joint a χ true >>= compile R rounds e a g p i) K =
      score (joint a χ true >>= compile R rounds e a g p i)
        (fun X ↦ K (perturb g p i v X)) := by
  unfold score
  suffices h : evalDist ((joint a χ true >>= compile R rounds e a g p i) >>= K) =
      evalDist ((joint a χ true >>= compile R rounds e a g p i) >>=
        fun X ↦ K (perturb g p i v X)) by rw [probOutput_congr rfl h]
  simp only [joint,ite_true,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun x ↦ ?_
  refine evalDist_bind_congr' _ fun u ↦ ?_
  let E := Equiv.addRight v
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun y ↦ ?_
  refine evalDist_bind_congr' _ fun Y ↦ ?_
  simp only [compile,map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  have hu : unitAt i (E y) = unitAt i y + unitAt i v := by
    funext j
    by_cases h : j = i <;> simp [unitAt,h,E]
  simp only [inject,perturb,hu,← add_assoc]
  rw [show (fun j ↦ if j = i then v else (0 : ZMod q)) = unitAt i v from rfl,add_sub_cancel_right]

/-- Twice the signed-choice gap on the independent ordinary sample. -/
noncomputable def contrastAt (v : ZMod q) (K : Raw → ProbComp Bool) :=
  2 * delta (joint a χ false >>= compile R rounds e a g p i)
    (joint a χ true >>= compile R rounds e a g p i)
    (signed 0 K (fun X ↦ K (perturb g p i v X)))

theorem comparison (v : ZMod q) (K : Raw → ProbComp Bool)
    (B : ℝ) (h : tvDist (joint a χ false >>= compile R rounds e a g p i)
      (source Wide g p e) ≤ B) :
    |(score (source Wide g p e) K -
      score (source Wide g p e) (fun X ↦ K (perturb g p i v X))) -
      contrastAt R rounds e a g p χ i v K| ≤ 2 * B := by
  let Y := joint a χ false >>= compile R rounds e a g p i
  have hs (L : Raw → ProbComp Bool) : |score Y L - score (source Wide g p e) L| ≤ B :=
    (abs_probOutput_toReal_sub_le_tvDist _ _).trans ((tvDist_bind_right_le L _ _).trans h)
  rw [contrastAt,delta_signed,delta,delta,cancel R rounds e a g p χ i v K]
  simp only [pow_zero,one_mul]
  have h1 := abs_le.mp (hs K)
  have h2 := abs_le.mp (hs (fun X ↦ K (perturb g p i v X)))
  unfold Y at h1 h2
  rw [abs_le]
  constructor <;> linarith

variable (D : Observer g n p) (j : Fin l) (z : ZMod q)

noncomputable def average :=
  𝔼 b, 𝔼 B, contrastAt R rounds e a g p χ i (z * (GSWStoredSecurityView.jointLayout g n p).weight i)
    (read g p D e (Star.Pin.pin b j true) B)

theorem average_bound (L : ℝ) (h : tvDist (joint a χ false >>= compile R rounds e a g p i)
    (source Wide g p e) ≤ L) :
    |difference Wide g p D e j i z - average R rounds e a g p χ i D j z| ≤ 2 * L := by
  unfold difference average value moved
  simp only [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  exact comparison R rounds e a g p χ i _ _ L h

variable [NeZero (errorCount g n p)]

noncomputable def gap (h : d < n) :=
  𝔼 u : Fin M, 𝔼 y : ZMod q,
    ((GSWStoredSecurityView.jointLayout g n p).coordinate u).elim (0 : ℝ) fun r ↦
      average R rounds (layout h r) a g p χ u (observer g p D) (first h) y

theorem gap_bound (h : d < n) (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T) :
    |Block.gap Wide g p D h - gap R rounds a g p χ D h| ≤
      2 * budget (n := n) (d := d) R rounds a g p E := by
  unfold Block.gap gap localGap
  simp only [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_)
  cases (GSWStoredSecurityView.jointLayout g n p).coordinate u with
  | none =>
    simp only [Option.elim,sub_self,abs_zero]
    unfold budget error Recycle.cost loss
    positivity
  | some r =>
    exact average_bound R rounds (layout h r) a g p χ u (observer g p D) (first h) y _
      (distance R rounds (layout h r) a g p χ u T E hb hs hχ he)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Reorder.Block.Fixed.Circuit (Small Hard)
open IntervalCover.Circuit (HardAt)

local instance count_pos (k : ℕ) : NeZero (count k) :=
  ⟨by unfold count errorCount publicSamples; omega⟩

variable {r : ℕ → ℕ} (h : ∀ k, r k < dimension k)
  (A : ∀ k, ViewObserver k) {P : Polynomial ℕ} {prefixRows : ℕ → ℕ}

noncomputable def remaining (h : ∀ k, r k < dimension k) (A : ∀ k, ViewObserver k) (k : ℕ) :=
  gap (wideRadius k) (retries k) (cutoff k) (native k) (publicSamples k) (narrow k) (A k) (h k)

theorem approximation (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ r k) :
    negligible (fun k ↦ ENNReal.ofReal |Block.remaining A h k - remaining h A k|) := by
  have hv := Core.hash_negligible lo (fun k ↦ Fintype.card (Vec (modulus k) (r k))) (by
    intro k
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _))
  have hx : negligible (fun k ↦ ENNReal.ofReal
      (loss (count k) (wideRadius k) (retries k) (narrowPrecision k))) := by
    refine negligible_of_le ?_ (overhead_negligible rowPolynomial)
    intro k
    rw [rowPolynomial_eval]
    apply ENNReal.ofReal_le_ofReal
    unfold overhead loss
    gcongr
    exact Nat.le_add_right _ _
  have ht := negligible_ofReal_add
    (negligible_ofReal_add (Core.flood_negligible (fun k ↦ (h k).le)) hv) hx
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht ht)
  filter_upwards [Filter.eventually_ge_atTop 7] with k hk
  rw [← two_mul]
  exact ENNReal.ofReal_le_ofReal (gap_bound (wideRadius k) (retries k) (cutoff k) (native k)
    (publicSamples k) (narrow k) (A k) (h k) (tolerance k) (narrowPrecision k)
    rfl (Product.scale_bound k (by omega)) (narrow_support_bound k)
    (SingleScale.tolerance_bound k hk))

theorem circular_iff (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ r k)
    (hd : Small A P) (hl : HardAt prefixRows) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining h A k|) :=
  (Block.circular_iff A h hd hl).trans (Internal.Shuffle.transfer _ _ (approximation h A lo))

theorem cubic_iff (hd : Small A P) (hl : Hard Reorder.Block.cubic) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining cubic_lt A k|) := by
  refine (Dimension.circular_iff cubic_lt A hd hl).trans
    (Internal.Shuffle.transfer _ _ (approximation cubic_lt A ?_))
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  rw [Core.width_eq k (by omega)]
  unfold Reorder.Block.cubic scale
  nlinarith [Nat.mul_le_mul_left ((k+1)^2) (show 3 ≤ k+1 by omega)]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame
