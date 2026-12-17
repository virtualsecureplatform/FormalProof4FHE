import FormalProof4FHE.LWE.GSWOneCircularSwitchSeparate
import FormalProof4FHE.LWE.GSWOneCircularCoreFamily

/-! # A single subset sum of a retained triangular table -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Recycle

section Finite
variable {q n d m r : ℕ} [NeZero q]
local notation "Input" => BatchTranscript (ZMod q) d r

def exchange (j : Fin m) : Equiv.Perm (Bits r × Coins r m) where
  toFun z := (z.2 j, Function.update z.2 j z.1)
  invFun z := (z.2 j, Function.update z.2 j z.1)
  left_inv z := by simp
  right_inv z := by simp

def column (X : Input) (u : Bits r) : Col q d :=
  LeftoverHash.binarySubsetSum (Recycle.pack.symm X) u

def putColumn (j : Fin m) (X : Input) (v : Col q d) (c : Coins r m) :=
  Recycle.pack (Function.update (Recycle.mix (Recycle.pack.symm X) c) j v)

omit [NeZero q] in
theorem restore (j : Fin m) (X : Input) (u : Bits r) (c : Coins r m) :
    putColumn j X (column X (c j)) (Function.update c j u) = recycle X c := by
  have he : Function.update (Recycle.mix (Recycle.pack.symm X) (Function.update c j u)) j
      (column X (c j)) = Recycle.mix (Recycle.pack.symm X) c := by
    funext i
    by_cases h : i = j <;> simp [h,Recycle.mix,column]
  rw [putColumn,he,pack_mix,Equiv.apply_symm_apply]

omit [NeZero q] in
theorem sample (j : Fin m) (X : Input)
    (K : BatchTranscript (ZMod q) d m → ProbComp Bool) :
    evalDist (do
      let u ← $ᵗ Bits r
      let c ← $ᵗ Coins r m
      K (putColumn j X (column X u) c)) =
    evalDist (do
      let c ← $ᵗ Coins r m
      K (recycle X c)) := by
  let H := fun z : Bits r × Coins r m ↦ K (putColumn j X (column X z.1) z.2)
  have he := split_draw (Equiv.refl (Bits r × Coins r m)) H
  have hx := split_draw (exchange j) H
  refine he.trans (hx.symm.trans ?_)
  simp only [exchange,Equiv.coe_fn_mk,H,restore]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

variable (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
  (e f : Fin d ⊕ Fin (n-d) ≃ Fin n) (a R rounds : ℕ)
local notation "M" => errorCount g n p
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Tri" => BatchTranscript (ZMod q) d N
local notation "Wide" => UniformInterval.sample q R rounds
local notation "C" => Core.compiler e a g p

def receive (z : Raw) (j : Fin M) (X : Tri) (v : Col q d) : ProbComp Bool := do
  let c ← $ᵗ Coins N M
  let Y ← assemble C R rounds X (putColumn j X v c)
  onHalf g p D e z Y

theorem real_law (z : Raw) (j : Fin M) (X : Tri) :
    evalDist (do
      let u ← $ᵗ Bits N
      receive g p D e a R rounds z j X (column X u)) =
      evalDist (generate C R rounds X >>= onHalf g p D e z) := by
  simp only [generate,bind_assoc,receive]
  exact sample j X (fun W ↦ assemble C R rounds X W >>= onHalf g p D e z)

theorem shifted (z : Raw) (j : Fin M) (X : Tri) (v : Col q d) (w : ZMod q) :
    receive g p D e a R rounds z j X (v.1,v.2+w) =
      receive g p D e a R rounds (bump g p e j w + z) j X v := by
  let h : Half := (0,fun i ↦ if i = j then w else 0)
  have he (c : Coins N M) :
      putColumn j X (v.1,v.2+w) c = putColumn j X v c + h := by
    refine Prod.ext ?_ ?_
    · ext i l
      let A := Recycle.mix (Recycle.pack.symm X) c
      change (Function.update A j (v.1,v.2+w) l).1 i =
        (Function.update A j v l).1 i + 0
      by_cases hl : l = j <;> simp [hl]
    · funext l
      let A := Recycle.mix (Recycle.pack.symm X) c
      change (Function.update A j (v.1,v.2+w) l).2 =
        (Function.update A j v l).2 + (if l = j then w else 0)
      by_cases hl : l = j <;> simp [hl]
  simp only [receive,he,assemble,NoiseFlooding.flood,GSWTranscriptCompiler.simulate,
    bind_assoc,pure_bind,Prod.fst_add,Prod.snd_add]
  congr 1
  funext c
  congr 1
  funext y
  have hx (W : Half) :
      onHalf g p D e z (W+h) = onHalf g p D e (bump g p e j w + z) W := by
    simp only [onHalf,Fixed.shifted,pad_sum,add_assoc]
    rfl
  rw [← hx]
  apply congrArg (onHalf g p D e z)
  refine Prod.ext ?_ ?_
  · simp [h]
  · simp only [Prod.snd_add]
    abel

variable (T : ProbComp (BatchTranscript (ZMod q) d (d.choose 2)))

/-- The test receives the table and one subset sum. The selector stays private. -/
def experiment (z : Raw) (j : Fin M) (randomize : Bool) : ProbComp Bool := do
  let X ← T
  let u ← $ᵗ Bits N
  let v := column X u
  if randomize then do
    let y ← $ᵗ ZMod q
    receive g p D e a R rounds z j X (v.1,y)
  else receive g p D e a R rounds z j X v

local notation "trialRun" => experiment g p D e a R rounds T

theorem assembled (z : Raw) (j : Fin M) :
    evalDist (trialRun z j false) =
      evalDist ((T >>= generate C R rounds) >>= onHalf g p D e z) := by
  simp only [experiment,Bool.false_eq_true,↓reduceIte,bind_assoc]
  exact evalDist_bind_congr' _ fun X ↦ real_law g p D e a R rounds z j X

theorem cancel (z : Raw) (j : Fin M) (w : ZMod q) :
    evalDist (trialRun (bump g p e j w + z) j true) = evalDist (trialRun z j true) := by
  simp only [experiment,↓reduceIte]
  refine evalDist_bind_congr' _ fun X ↦ evalDist_bind_congr' _ fun u ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross (Equiv.addRight w)
    (Equiv.addRight w).bijective]
  refine evalDist_bind_congr' _ fun y ↦ ?_
  exact congrArg evalDist (shifted g p D e a R rounds z j X ((column X u).1,y) w).symm

noncomputable def gap (z : Raw) (j : Fin M) :=
  Pr[= true | trialRun z j false].toReal - Pr[= true | trialRun z j true].toReal

local notation "tableVal" => gap g p D e a R rounds T

noncomputable def gain :=
  |𝔼 j : Fin M, 𝔼 b, 𝔼 B,
    ((tableVal (offsetAt g p e f b B j.val) j - tableVal (offsetAt g p e f b B (j.val+1)) j) / 2)|

noncomputable def stageAt (t : ℕ) :=
  𝔼 b, 𝔼 B, score (T >>= generate C R rounds)
    (onHalf g p D e (offsetAt g p e f b B t))

local notation "A" => stageAt g p D e f a R rounds T

theorem mean (j : Fin M) :
    (𝔼 b, 𝔼 B,
      ((tableVal (offsetAt g p e f b B j.val) j - tableVal (offsetAt g p e f b B (j.val+1)) j) / 2)) =
    (A j.val - A (j.val+1)) / 2 := by
  have he (b : Bits (n-d)) (B : Masks q (n-d) M) :
      evalDist (trialRun (offsetAt g p e f b B (j.val+1)) j true) =
      evalDist (trialRun (offsetAt g p e f b B j.val) j true) := by
    rw [Separate.next,cancel]
  simp only [gap,probOutput_congr rfl (he _ _),sub_sub_sub_cancel_right,
    probOutput_congr rfl (assembled g p D e a R rounds T _ _),stageAt,score,
    div_eq_mul_inv,← Finset.expect_mul,Finset.expect_sub_distrib]

theorem telescope (hm : 0 < M) :
    2 * (M:ℝ) * gain g p D e f a R rounds T = |A 0 - A M| := by
  have he : (∑ j : Fin M, (A j.val - A (j.val+1))) = A 0 - A M := by
    rw [Finset.sum_fin_eq_sum_range,← Finset.sum_range_sub' A M]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  unfold gain
  simp_rw [mean]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← Finset.sum_div,he,abs_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by positivity : (0:ℝ) < M)]
  field_simp

theorem block_score (z : Raw) :
    score (Core.block e g p R rounds) (onHalf g p D e z) =
      probe g p Wide D e z := by
  unfold probe conditionalScore score Core.block
  rw [bind_assoc,BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Reduction.draw,Reduction.emit,Twin.fixed,bind_assoc,pure_bind,zero_add]
  have he (U : Masks q d M) (y : Fin M → ZMod q) :
      (U,vecMul (binaryEmbed s) U + internal e g p s + y) =
        (U,vecMul (binaryEmbed s) U + y) + ((0,internal e g p s) : Half) :=
    Prod.ext (add_zero _).symm (add_right_comm _ _ _)
  simp only [he,onHalf,Fixed.shifted,pad_sum]
  simp only [add_assoc]

theorem distance (t : ℕ) {δ : ℝ}
    (h : tvDist (T >>= generate C R rounds) (Core.block e g p R rounds) ≤ δ) :
    |A t - Separate.stage g p Wide D e f t| ≤ δ := by
  unfold stageAt Separate.stage
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  rw [← block_score]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans ((tvDist_bind_right_le _ _ _).trans h)

theorem endpoints (hm : 0 < M) (hf : apart e f) {δ : ℝ}
    (h : tvDist (T >>= generate C R rounds) (Core.block e g p R rounds) ≤ δ) :
    |2 * (M:ℝ) * gain g p D e f a R rounds T -
      2 * (M:ℝ) * bias g p Wide D e f| ≤ δ + δ := by
  rw [telescope _ _ _ _ _ _ _ _ _ hm,Separate.exact _ _ _ _ _ _ hm hf,← first g p Wide D e f,
    ← last g p Wide D e f hf]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (distance _ _ _ _ _ _ _ _ _ _ h)
    (distance _ _ _ _ _ _ _ _ _ _ h))

theorem uniform_gain (hm : 0 < M) :
    2 * (M:ℝ) * gain g p D e f a R rounds ($ᵗ Tri) ≤
      2 * Recycle.cost N M (Fintype.card (Col q d)) := by
  let U := ($ᵗ Tri)
  let V := ($ᵗ Half)
  let H := 𝔼 b, 𝔼 B, score V (onHalf g p D e (exterior g p e b B))
  have ht (t : ℕ) : |stageAt g p D e f a R rounds U t - H| ≤
      Recycle.cost N M (Fintype.card (Col q d)) := by
    unfold stageAt H
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
    have hu : score V (onHalf g p D e (offsetAt g p e f b B t)) =
        score V (onHalf g p D e (exterior g p e b B)) := uniform_shift g p D e _ _
    rw [← hu]
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
      ((tvDist_bind_right_le _ _ _).trans (Recycle.uniform_le C R rounds))
  rw [telescope _ _ _ _ _ _ _ _ _ hm,two_mul (Recycle.cost _ _ _)]
  exact (abs_sub_le _ H _).trans (add_le_add (ht 0) ((abs_sub_comm _ _).le.trans (ht M)))

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem enough : ∀ᶠ k in Filter.atTop, Core.width k ≤ cubic k := by
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  rw [Core.width_eq k (by omega)]
  unfold cubic scale
  nlinarith [Nat.mul_le_mul_left ((k+1)^2) (show 3 ≤ k+1 by omega)]

abbrev Source (k : ℕ) := BatchTranscript (ZMod (modulus k)) (cubic k) ((cubic k).choose 2)

noncomputable def measured (k : ℕ) (D : ViewObserver k) (T : ProbComp (Source k)) :=
  gain (native k) (publicSamples k) D (left k) (right k) (cutoff k) (wideRadius k) (retries k) T

noncomputable def target (k : ℕ) (D : ViewObserver k) :=
  measured k D (Triangle.source (cutoff k) (narrow k) (cubic k))

theorem compression (D : ∀ k, ViewObserver k) :
    negligible (fun k ↦ ENNReal.ofReal |target k (D k) - challenge k (D k)|) := by
  have hv := Core.hash_negligible enough
    (fun k ↦ Fintype.card (Vec (modulus k) (cubic k))) (by
      intro k
      simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _))
  have h := negligible_ofReal_add (Core.flood_negligible Block.fits) hv
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h h)
  filter_upwards [Filter.eventually_ge_atTop 7] with k hk
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < count k := by unfold count errorCount publicSamples; omega
  have hp : 1 ≤ 2 * (count k:ℝ) := by
    have : 1 ≤ (count k:ℝ) := by exact_mod_cast hm
    linarith
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _) hp) ?_
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * (count k:ℝ)),← abs_mul,mul_sub]
  exact endpoints _ _ _ _ _ _ _ _ _ hm (separated k)
    (Core.distance (left k) (cutoff k) (native k) (publicSamples k)
      (narrow k) (wideRadius k) (retries k) (tolerance k) (narrowPrecision k) rfl
      (Product.scale_bound k (by omega)) (narrow_support_bound k)
      (SingleScale.tolerance_bound k hk))

theorem uniform (D : ∀ k, ViewObserver k) :
    negligible (fun k ↦ ENNReal.ofReal (measured k (D k) ($ᵗ Source k))) := by
  have hc := Core.hash_negligible enough
    (fun k ↦ Fintype.card (Col (modulus k) (cubic k))) (by
      intro k
      simp only [Col,Vec,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
        pow_succ,le_refl])
  refine negligible_of_le ?_ hc
  intro k
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < count k := by unfold count errorCount publicSamples; omega
  have hp : 1 ≤ (count k:ℝ) := by exact_mod_cast hm
  have hn : 0 ≤ measured k (D k) ($ᵗ Source k) := abs_nonneg _
  refine (le_mul_of_one_le_left hn hp).trans ?_
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← mul_assoc]
  exact uniform_gain (native k) (publicSamples k) (D k) (left k) (right k)
    (cutoff k) (wideRadius k) (retries k) hm

theorem circular_iff {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target k (D k))) := by
  rw [Separate.circular_iff hl D hd]
  have h := compression D
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add h ht)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum
