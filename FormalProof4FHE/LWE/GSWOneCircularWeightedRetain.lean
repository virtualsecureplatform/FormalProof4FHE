import FormalProof4FHE.LWE.GSWOneCircularWeightedResidual

/-! # Retaining the matrix error on a known part of the weighted secret -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Retain
open GSWSelfKey Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open FormalProof4FHE.BlockBinary (matrixErrorSampler)

abbrev Bits (n : ℕ) := Fin n → Bool
variable {q n d m h l : ℕ} [NeZero q]

local notation "N" => n + n.choose 2

def rekey (a : ℕ) (f : Bits h → Bits n) (v : Vec q (n+n.choose 2))
    (C : Seed q n d) (s : Bits h) := hash a C (f s) - v ᵥ* C

theorem universal (a : ℕ) (f : Bits h → Bits n) (hf : Function.Injective f)
    (v : Vec q (n+n.choose 2)) :
    LeftoverHash.IsTwoUniversal (Seed q n d) (Bits h) (Vec q d) (rekey a f v) := by
  intro s t hst
  simpa only [rekey, sub_left_inj] using
    Extract.universal (q := q) (d := d) a (f s) (f t) (hf.ne hst)

theorem extract (a : ℕ) (f : Bits h → Bits n) (hf : Function.Injective f)
    (v : Vec q (n+n.choose 2)) :
    tvDist (LeftoverHash.hashed (rekey (d := d) a f v))
      ($ᵗ (Seed q n d × Vec q d)) ≤ loss q h d := by
  simpa only [LeftoverHash.ideal, loss, Bits, Vec, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using
    LeftoverHash.leftover_hash_lemma _ (universal (d := d) a f hf v)

variable (χ : ProbComp (ZMod q)) (K : Test q n m)
local notation "Z" => matrixErrorSampler (n+n.choose 2) m χ

def translate (v : Vec q (n+n.choose 2)) : Test q n m :=
  fun X ↦ K (X.1, X.2 + v ᵥ* X.1)

theorem blind_eq (d : ℕ) (v : Vec q (n+n.choose 2)) :
    evalDist (blind Z (translate K v) d) = evalDist (blind Z K d) := by
  unfold blind finish translate
  refine evalDist_bind_congr' _ fun H ↦ evalDist_bind_congr' _ fun C ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun E ↦ ?_
  exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective (v ᵥ* (C * H + E)))
    (fun y ↦ K (C * H + E, y))

variable (d a : ℕ) (e : Bits l × Bits h ≃ Bits n)
  (V : Bits l → Vec q (n+n.choose 2))

def kept := do
  let u ← $ᵗ Bits l
  let C ← $ᵗ Seed q n d
  let s ← $ᵗ Bits h
  let H ← $ᵗ Matrix (Fin d) (Fin m) (ZMod q)
  let z ← ProbComp.sampleIID m χ
  let E ← Z
  K (C * H + E, hash a C (e (u,s)) ᵥ* H + V u ᵥ* E + z)

def driver (X : BatchTranscript (ZMod q) d m) := do
  let u ← $ᵗ Bits l
  liftTest Z (translate K (V u)) X


theorem kept_eq :
    kept χ K d a e V =
    (($ᵗ Bits l) >>= fun u ↦
      LeftoverHash.hashed (rekey (d := d) a (fun s ↦ e (u,s)) (V u)) >>=
        post χ Z (translate K (V u))) := by
  simp only [kept, LeftoverHash.hashed, post, finish, rekey, translate, bind_assoc,
    pure_bind, sub_vecMul, vecMul_add, vecMul_vecMul]
  congr 1
  funext u
  congr 1
  funext C
  congr 1
  funext s
  congr 1
  funext H
  congr 1
  funext z
  congr 1
  funext E
  congr 2
  abel

theorem real_law :
    evalDist (LearningWithErrors.realExperiment (binary d m χ) (driver χ K d V)) =
      evalDist (($ᵗ Bits l) >>= fun u ↦
        ($ᵗ (Seed q n d × Vec q d)) >>= post χ Z (translate K (V u))) := by
  unfold LearningWithErrors.realExperiment driver
  rw [evalDist_bind_bind_swap]
  exact evalDist_bind_congr' _ fun u ↦ lifted_real χ Z (translate K (V u))

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (binary d m χ) (driver χ K d V)) =
      evalDist (blind Z K d) := by
  unfold LearningWithErrors.randomExperiment driver
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits l) (by simp)]
  exact evalDist_bind_congr' _ fun u ↦
    (lifted_uniform χ Z (translate K (V u))).trans (blind_eq χ K d (V u))

theorem compression :
    (kept χ K d a e V).boolDistAdvantage (blind Z K d) ≤
      loss q h d + LearningWithErrors.realAdvantage (binary d m χ) (driver χ K d V) := by
  rw [advantage_eq_boolDistAdvantage, kept_eq]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (real_law χ K d V), probOutput_congr rfl (uniform_law χ K d V)]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans ?_
  apply tvDist_bind_left_le_const'
  intro u
  exact (tvDist_bind_right_le _ _ _).trans
    (extract a (fun s ↦ e (u,s)) (fun _ _ he ↦ (Prod.mk.inj (e.injective he)).2) (V u))

noncomputable def gap :=
  (withError χ K d a).boolDistAdvantage (kept χ K d a e V)

private theorem chain (a b c d e : ℝ) :
    |(|a-e| - |b-c|)| ≤ |b-a| + (|c-d| + |d-e|) := by
  apply (abs_abs_sub_abs_le _ _).trans
  rw [show a-e-(b-c) = (a-b) + ((c-d)+(d-e)) by ring]
  exact (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_sub_comm _ _)) (abs_add_le _ _))

theorem comparison [NeZero (n+n.choose 2)] :
    |LearningWithErrors.realAdvantage (weighted χ n m a) K - gap χ K d a e V| ≤
      rowCost χ (active (d := d) χ K a) +
      ((loss q h d + LearningWithErrors.realAdvantage (binary d m χ) (driver χ K d V)) +
        rowCost χ (inactive (d := d) K)) := by
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (compression χ K d a e V) le_rfl))
  unfold rowCost
  rw [← mask_cost, ← mask_cost, advantage_eq_boolDistAdvantage,
    advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  unfold gap ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (active_real (d := d) χ K a),
    probOutput_congr rfl (active_uniform (d := d) χ K a),
    probOutput_congr rfl (inactive_real (d := d) χ K),
    probOutput_congr rfl (inactive_uniform (d := d) χ K a)]
  exact chain _ _ _ _ _


section Family
variable (O : ∀ k, ViewObserver k)

def hidden (k : ℕ) := scale k ^ 5 + 2*k
def visible (k : ℕ) := dimension k - hidden k

theorem fits (k : ℕ) : hidden k ≤ dimension k := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have ht : 2*k ≤ scale k ^ 5 := by
    have : scale k ^ 2 ≤ scale k ^ 5 := Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
    unfold scale at *
    nlinarith
  unfold hidden
  omega

theorem margin (k : ℕ) :
    modulus k ^ size k * 2^(2*k) ≤ 2 ^ hidden k := by
  unfold modulus size hidden
  rw [← pow_mul, ← pow_add, ← pow_add]

theorem negligible_loss :
    negligible (fun k ↦ ENNReal.ofReal (loss (modulus k) (hidden k) (size k))) := by
  refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
  intro k
  apply ENNReal.ofReal_le_ofReal
  unfold loss
  refine (div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm k 2]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast margin k

abbrev Partition (k : ℕ) := Bits (visible k) × Bits (hidden k) ≃ Bits (dimension k)
abbrev Offset (k : ℕ) :=
  Bits (visible k) → Vec (modulus k) (dimension k + (dimension k).choose 2)

variable (P : ∀ k, Partition k) (F : ∀ k, Offset k)

noncomputable def alternative (k : ℕ) :=
  gap (narrow k) (derived k O) (size k) (cutoff k) (P k) (F k)

noncomputable def offsetTest (k : ℕ) := driver (narrow k) (derived k O) (size k) (F k)

local instance full_ne (k : ℕ) : NeZero (dimension k + (dimension k).choose 2) := ⟨by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have : 0 < scale k := by unfold scale; omega
  have : 0 < dimension k := hn.symm ▸ (by positivity : 0 < 2 * scale k ^ 5)
  omega⟩

theorem circular_iff_offset
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (realDriver O k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (idealDriver O k)))
    (ht : negligibleTest (offsetTest O F)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (alternative O P F k)) := by
  rw [circular_iff_weighted O hz]
  let f := fun k ↦ LearningWithErrors.realAdvantage (problem k) (derived k O)
  have h : negligible (fun k ↦ ENNReal.ofReal |f k - alternative O P F k|) := by
    unfold negligibleTest at ht
    refine negligible_of_le ?_ (negligible_ofReal_add (rows_negligible _ hr)
      (negligible_ofReal_add (negligible_ofReal_add negligible_loss ht) (rows_negligible _ hi)))
    intro k
    exact ENNReal.ofReal_le_ofReal (comparison (narrow k) (derived k O) (size k) (cutoff k) (P k) (F k))
  change negligible (fun k ↦ ENNReal.ofReal (f k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (f k - alternative O P F k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f k - alternative O P F k)])


abbrev Layout (k : ℕ) := Fin (visible k) ⊕ Fin (hidden k) ≃ Fin (dimension k)

def standard (k : ℕ) : Layout k :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel (fits k)))

end Family

section Block
variable (p : Fin l ⊕ Fin h ≃ Fin n)

def part (u : Bits l) := Restriction.join p Bool (u, fun _ ↦ false)

omit [NeZero q] in
theorem linear_retained (u : Bits l) (s : Bits h) (i : Fin l) :
    features (q := q) a (Restriction.join p Bool (u,s)) (finSumFinEquiv (.inl (p (.inl i)))) =
    features (q := q) a (part p u) (finSumFinEquiv (.inl (p (.inl i)))) := by
  simp [features, Restriction.join, binaryEmbed, part]

omit [NeZero q] in
theorem quadratic_retained (u : Bits l) (s : Bits h) (i j : Fin l)
    (hij : p (.inl i) < p (.inl j)) :
    features (q := q) a (Restriction.join p Bool (u,s))
      (finSumFinEquiv (.inr (rank _ _ hij))) =
    features (q := q) a (part p u) (finSumFinEquiv (.inr (rank _ _ hij))) := by
  simp only [features, Equiv.symm_apply_apply, Sum.elim_inr, signal_rank, binaryEmbed,
    part, Restriction.join, Equiv.coe_fn_mk, Sum.elim_inl]

def couple (full : Bool) := do
  let u ← $ᵗ Bits l
  let C ← $ᵗ Seed q n d
  let s ← $ᵗ Bits h
  let H ← $ᵗ Matrix (Fin d) (Fin m) (ZMod q)
  let z ← ProbComp.sampleIID m χ
  let E ← matrixErrorSampler (n+n.choose 2) m χ
  let x := Restriction.join p Bool (u,s)
  let y := if full then x else part p u
  K (C * H + E, hash a C x ᵥ* H + features a y ᵥ* E + z)

theorem couple_real :
    evalDist (withError χ K d a) = evalDist (couple χ K d a p true) := by
  unfold withError couple
  simp only [ite_true]
  rw [evalDist_bind_bind_swap]
  rw [← Restriction.split_draw (Restriction.join p Bool)]
  exact evalDist_bind_congr' _ fun u ↦ evalDist_bind_bind_swap _ _ _

noncomputable def blockGap :=
  (couple χ K d a p true).boolDistAdvantage (couple χ K d a p false)

theorem block_eq :
    blockGap χ K d a p = gap χ K d a (Restriction.join p Bool)
      (fun u ↦ features a (part p u)) := by
  unfold gap blockGap ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (couple_real χ K d a p)]
  rfl

end Block

variable (O : ∀ k, ViewObserver k) (L : ∀ k, Layout k)

attribute [local instance] full_ne

noncomputable def blockTest :=
  offsetTest O (fun k u ↦ features (cutoff k) (part (L k) u))

theorem circular_iff_block
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (realDriver O k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (idealDriver O k)))
    (ht : negligibleTest (blockTest O L)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      (blockGap (narrow k) (derived k O) (size k) (cutoff k) (L k))) := by
  simp only [block_eq]
  exact circular_iff_offset O (fun k ↦ Restriction.join (L k) Bool)
    (fun k u ↦ features (cutoff k) (part (L k) u)) hz hr hi ht

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Retain
