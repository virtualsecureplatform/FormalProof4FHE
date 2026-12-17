import FormalProof4FHE.LWE.GSWOneCircularWeightedShear

/-! # Pointwise stability of the stored-key test under small body changes -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.Stability
open GSWSelfKey Recycle Reduction TFHE.NoiseBounds GSWSampling GSWTranscriptCompiler

variable {n q : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p a R rounds : ℕ)
local notation "N" => n.choose 2
local notation "M" => errorCount g n p
local notation "C" => Product.compiler g p a read
local notation "Wide" => UniformInterval.sample q R rounds
local notation "Mask" => Matrix (Fin n) (Index n) (ZMod q)

theorem term (T : ℕ)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (A : Mask) (y f : Vec q N)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ T)
    (i : Fin M) :
    (Product.term g p a read (A,y+f) i).1 = (Product.term g p a read (A,y) i).1 ∧
    (LatticeCrypto.centeredRepr ((Product.term g p a read (A,y+f) i).2 -
      (Product.term g p a read (A,y) i).2)).natAbs ≤ 2^a := by
  have hz : (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ 2^a := by
    simpa using (centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le (2^a))
  refine Fin.addCases (m := p) (n := GSWQuadraticPreimageGSW.columns g n) ?_ ?_ i
  · intro j
    simpa [Product.term] using hz
  intro c
  simp only [Product.term, Fin.addCases_right, Product.control]
  split
  · simpa using hz
  split
  · simpa using hz
  unfold Product.amplify
  split
  · simpa using hz
  simp only [read]
  split
  · simp only [Pi.add_apply, mul_add, add_sub_cancel_left, true_and]
    refine (centeredRepr_mul_natAbs_le _ _).trans (le_trans (Nat.mul_le_mul ?_ (hf _)) (hs (selfKeyPosition n g.levels c).2.2))
    simpa using centeredRepr_natCast_natAbs_le (q := q)
      (2 ^ ((selfKeyPosition n g.levels c).2.2.val - a))
  · simpa using hz

omit [NeZero q] in
theorem mix_add (y f : Vec q N) (c : Coins N M) :
    mix (y+f) c = mix y c + mix f c := by
  funext i
  simp only [mix, LeftoverHash.binarySubsetSum, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases c i j <;> simp

theorem assemble_shift (T : ℕ)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (A : Mask) (y f : Vec q N)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ T) (c : Coins N M) :
    tvDist (assemble C R rounds (A,y+f) (recycle (A,y+f) c))
      (assemble C R rounds (A,y) (recycle (A,y) c)) ≤ loss M R rounds (N*T + 2^a) := by
  let delta := (C (A,y+f)).2 - (C (A,y)).2
  let z := mix f c + delta
  have hm : (C (A,y+f)).1 = (C (A,y)).1 := by
    ext i j
    simp only [Product.compiler, Matrix.add_apply, of_apply, (term g p a T hs A y f hf j).1]
  let P := fun e : Vec q M ↦ ((recycle (A,y) c).1 - (C (A,y)).1, mix y c + (C (A,y)).2 + e)
  have he : assemble C R rounds (A,y+f) (recycle (A,y+f) c) =
      P <$> (do let e ← ProbComp.sampleIID M Wide; pure (z + e)) := by
    simp only [assemble, NoiseFlooding.flood, simulate, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, P, z, delta, recycle, batch, hm, mix_add]
    congr 1
    funext e
    congr 2
    abel
  have he2 : assemble C R rounds (A,y) (recycle (A,y) c) =
      P <$> ProbComp.sampleIID M Wide := by
    simp only [assemble, NoiseFlooding.flood, simulate, map_eq_bind_pure_comp,
      Function.comp_def, P, recycle, batch]
  rw [he, he2]
  refine (tvDist_map_le P _ _).trans ?_
  have hiid := FiniteProduct.tvDist_add_fin_mOfFn_le_sum M Wide z
  simp only [map_eq_bind_pure_comp, Function.comp_def] at hiid
  refine hiid.trans ?_
  refine le_trans (b := ∑ _ : Fin M,
    (((N*T+2^a : ℕ) : ℝ) / (2 * R + 1) + 2 * (1 / 2 : ℝ) ^ rounds)) ?_ (by simp [loss, mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hi : (LatticeCrypto.centeredRepr (z i)).natAbs ≤ N * T + 2^a :=
    (centeredRepr_add_natAbs_le _ _).trans
      (Nat.add_le_add (mix_bound f T hf c i) (term g p a T hs A y f hf i).2)
  gcongr

theorem test_shift (U : MixedBasis.Basis q n) (D : Observer g n p) (B T : ℕ)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (hu : MixedBasis.Short U B T) (A : Mask) (y f : Vec q N)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ B) :
    tvDist (MixedBasis.test U a g p R rounds D (A,y+f))
      (MixedBasis.test U a g p R rounds D (A,y)) ≤ loss M R rounds (N*(T+2^a) + 2^a) := by
  refine (tvDist_bind_right_le (liftObserver g n p D) _ _).trans ?_
  simp only [MixedBasis.prepare, MixedBasis.rotate, add_vecMul, generate]
  apply tvDist_bind_left_le_const'
  intro c
  refine (assemble_shift g p a R rounds T hs _ _ _ (MixedBasis.short U hu f hf) c).trans ?_
  unfold loss
  have hn : N*T + 2^a ≤ N*(T+2^a) + 2^a := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)) le_rfl) (by positivity)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open MixedBasis (digitMod expand)
open FreeMask (Coeff project)
open FreeMask.Extract (Errors)

def budget (k : ℕ) := dimension k * narrowPrecision k

theorem room (k : ℕ) (hk : 29 ≤ k) :
    budget k * (samples k * digitMod k) ≤ tolerance k := by
  have hs : samples k ≤ dimension k ^ 2 := by
    unfold samples
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have ht : 30 ≤ scale k := by unfold scale; omega
  have hp : scale k ≤ 2 ^ scale k := Nat.lt_two_pow_self.le
  have hd := hn.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 5))
  refine (Nat.mul_le_mul (Nat.mul_le_mul hd (Nat.pow_le_pow_left hp 4))
    (Nat.mul_le_mul_right _ (hs.trans (Nat.pow_le_pow_left hd 2)))).trans ?_
  unfold digitMod tolerance
  rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by
    have : 30 * scale k ≤ scale k ^ 2 := by nlinarith
    omega)

theorem short_of_room {k B : ℕ} (hB : B * (samples k * digitMod k) ≤ tolerance k) (U : MixedBasis.SmallBasis k) :
    MixedBasis.Short (expand U) B (tolerance k) := by
  intro j
  refine le_trans (Nat.mul_le_mul_left _ ?_) hB
  rw [expand, inv_inv]
  calc
    _ ≤ ∑ _ : Index (dimension k), digitMod k := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (centeredRepr_natCast_natAbs_le (q := modulus k)
        ((U⁻¹).val i j).val).trans (ZMod.val_lt _).le
    _ = _ := by simp [Index, samples]

theorem short {k : ℕ} (hk : 29 ≤ k) (U : MixedBasis.SmallBasis k) :
    MixedBasis.Short (expand U) (budget k) (tolerance k) :=
  short_of_room (room k hk) U

variable (k : ℕ) (O : ∀ k, ViewObserver k)
local notation "V" => Vec (modulus k) (Nat.choose (dimension k) 2)

theorem check_shift_of_room {T : ℕ} (hT : T * (samples k * digitMod k) ≤ tolerance k) (hk : 29 ≤ k) (B : Coeff k)
    (A : Matrix (Fin (dimension k)) (Index (dimension k)) (ZMod (modulus k))) (y f : V)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ T) :
    tvDist (FreeMask.check k O B (A,y+f)) (FreeMask.check k O B (A,y)) ≤
      MixedBasis.floodCost k := by
  unfold FreeMask.check
  split
  next h =>
    exact test_shift (native k) (publicSamples k) (cutoff k) (wideRadius k) (retries k)
      (expand (project k h.unit)) (O k) T (tolerance k)
      (Product.scale_bound k (by omega)) (short_of_room hT _) A y f hf
  · rw [tvDist_self]
    unfold MixedBasis.floodCost loss
    positivity

theorem check_shift (hk : 29 ≤ k) (B : Coeff k)
    (A : Matrix (Fin (dimension k)) (Index (dimension k)) (ZMod (modulus k))) (y f : V)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ budget k) :
    tvDist (FreeMask.check k O B (A,y+f)) (FreeMask.check k O B (A,y)) ≤
      MixedBasis.floodCost k :=
  check_shift_of_room k O (room k hk) hk B A y f hf

theorem observer_shift_of_room {T : ℕ} (hT : T * (samples k * digitMod k) ≤ tolerance k)
    (L : ∀ k, FreeMask.Extract.Retain.Layout k) (hk : 29 ≤ k)
    (A : Errors (modulus k) (dimension k) (Nat.choose (dimension k) 2)) (y f : V)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ T) :
    tvDist (FreeMask.Extract.Internal.observer O L k (A,y+f))
      (FreeMask.Extract.Internal.observer O L k (A,y)) ≤ MixedBasis.floodCost k := by
  unfold FreeMask.Extract.Internal.observer FreeMask.Extract.Internal.simulate
  apply tvDist_bind_left_le_const'
  intro u
  let X := FreeMask.Extract.Internal.shear (cutoff k) (L k) u A
  let z := FreeMask.features (cutoff k) (FreeMask.Extract.Retain.part (L k) u) ᵥ* X
  change tvDist (FreeMask.derived k O (X, y + f + z)) (FreeMask.derived k O (X, y + z)) ≤ _
  rw [add_right_comm y f z]
  exact check_shift_of_room k O hT hk (FreeMask.split X).1 (rows (FreeMask.split X).2) (y+z) f hf

theorem observer_shift (L : ∀ k, FreeMask.Extract.Retain.Layout k) (hk : 29 ≤ k)
    (A : Errors (modulus k) (dimension k) (Nat.choose (dimension k) 2)) (y f : V)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ budget k) :
    tvDist (FreeMask.Extract.Internal.observer O L k (A,y+f))
      (FreeMask.Extract.Internal.observer O L k (A,y)) ≤ MixedBasis.floodCost k :=
  observer_shift_of_room k O (room k hk) L hk A y f hf

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.Stability
