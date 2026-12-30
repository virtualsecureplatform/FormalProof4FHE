import FormalProof4FHE.LWE.GSWOneCircularLevelAmplitudeSecurity

/-! # Conditional statistical distance for an ordinary short batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelResample
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Recycle (rows encode)
open IntervalCover (noise)
open FreeSet (aux rounds)
open FirstMask (draw)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (table)

open LevelAverage (joint)

open Recycle (mix recycle mix_bound encode_mix)

/-! ## Simulating a fresh interval-noise batch from one short table -/

section
variable (k z : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Masks" => Recycle.Table (Recycle.Vec (modulus (FreeSet.index k)) (aux k))
  (Nat.choose (aux k) 2)
local notation "Coins" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)
local notation "χ" => UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)
local notation "Tapes" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2) ×
  (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k)))
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s

def tape : ProbComp Tapes := do
  let c ← $ᵗ Coins
  let v ← ProbComp.sampleIID n χ
  return (c,v)

def reroll (T : Tapes) (X : Tr) : Tr :=
  recycle X T.1 + (0,T.2)

def run (X : Tr) := (fun T ↦ reroll k T X) <$> tape k

def ideal (s : Ks) (A : Masks) : ProbComp Tr :=
  encode (binaryEmbed s) A <$> ProbComp.sampleIID n χ

theorem uniform (s : Ks) :
    evalDist (($ᵗ Masks) >>= ideal k s) = evalDist (fresh s) := by
  unfold ideal
  simp only [Tangent.Twin.fixed,map_eq_bind_pure_comp,Function.comp_def]
  exact evalDist_bind_bijective_uniform_cross rows rows.bijective
    (fun A ↦ ProbComp.sampleIID n χ >>= fun f ↦ pure (draw s f A))

noncomputable def loss := (n:ℝ) * (((n*B:ℕ):ℝ) / (2*(WideCenter.radius k:ℝ)+1))

theorem add_bound (v : Ys) (hv : ∀ i, (mag (v i)).natAbs ≤ n*B) :
    tvDist ((fun f ↦ v + f) <$> ProbComp.sampleIID n χ) (ProbComp.sampleIID n χ) ≤ loss k := by
  refine (FiniteProduct.tvDist_add_fin_mOfFn_le_sum n χ v).trans ?_
  have he (i : Col) :
      FiniteProduct.addShiftDistance χ (v i) ≤ ((n*B:ℕ):ℝ) / (2*(WideCenter.radius k:ℝ)+1) := by
    refine (UniformInterval.shift_le_centered _ _ _).trans ?_
    gcongr
    exact hv i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,loss] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i

theorem fixed (s : Ks) (A : Masks) (f : Ys) (c : Coins)
    (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    tvDist ((fun v ↦ reroll k (c,v) (encode (binaryEmbed s) A f)) <$> ProbComp.sampleIID n χ)
      (ideal k s (mix A c)) ≤ loss k := by
  refine le_trans ?_ (add_bound k (mix f c) (mix_bound f B hf c))
  refine le_trans (le_of_eq ?_) (tvDist_map_le (encode (binaryEmbed s) (mix A c)) _ _)
  simp only [ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc]
  congr 2
  funext v
  rw [reroll,encode_mix]
  simp [encode,Recycle.batch,add_assoc]

theorem compare (s : Ks) (A : Masks) (f : Ys)
    (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    tvDist (run k (encode (binaryEmbed s) A f)) (fresh s) ≤
      loss k + RecycleVariance.error n A := by
  let T := ($ᵗ Coins) >>= fun c ↦ ideal k s (mix A c)
  refine (tvDist_triangle _ T _).trans (add_le_add ?_ ?_)
  · have he : run k (encode (binaryEmbed s) A f) = ($ᵗ Coins) >>= fun c ↦
        (fun v ↦ reroll k (c,v) (encode (binaryEmbed s) A f)) <$> ProbComp.sampleIID n χ := by
      simp only [run,tape,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
    rw [he]
    exact tvDist_bind_left_le_const' _ _ _ _ fun c ↦ fixed k s A f c hf
  have h := (tvDist_bind_right_le (ideal k s) _ _).trans
    (RecycleVariance.tv (m := n) A)
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind] at h
  unfold tvDist
  rw [← uniform]
  exact h

end

/-! ## The expected statistical distance on an ordinary table -/

section
variable (k z : ℕ)
local notation "J" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "errors" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "Masks" => Recycle.Table (Recycle.Vec (modulus (FreeSet.index k)) (aux k))
  (Nat.choose (aux k) 2)
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s

theorem capacity (hr : 3 ≤ rounds k) :
    Fintype.card (Recycle.Vec p d) * 2^(2*w) ≤ 2^n := by
  simp only [Recycle.Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [show p = 2^w by unfold modulus; rfl,← pow_mul,← pow_add,Nat.choose_two_right]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide)]
  have hx : 6*w ≤ d := Nat.mul_le_mul_right _ (by omega : 6 ≤ 2*rounds k)
  by_cases he : w = 0
  · simp [he]
  have hy : 6 ≤ d := by omega
  nlinarith only [Nat.mul_le_mul_right (d+2) hx,Nat.mul_le_mul_left d
    (show d+2 ≤ 3*(d-1) by omega)]

theorem leftover (hr : 3 ≤ rounds k) :
    (𝔼 A : Masks, RecycleVariance.error n A) ≤ (n:ℝ)*(1/2:ℝ)^w := by
  refine RecycleVariance.rate (fun _ : Unit ↦ RecycleVariance.error n) (fun _ ↦ ())
    (fun _ ↦ RecycleVariance.estimate _ _) ?_
  simpa using capacity k hr

noncomputable def price := loss k + (n:ℝ)*(1/2:ℝ)^w

noncomputable def distance (s : Ks) (X : Tr) := tvDist (run k X) (fresh s)

theorem real (hr : 3 ≤ rounds k) (s : Ks) :
    expectation (trial s) (distance k s) ≤ price k := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine le_trans (b := 𝔼 A : Masks, (loss k + RecycleVariance.error n A)) ?_ ?_
  · refine le_trans (b := 𝔼 A : Masks, expectation errors fun f ↦
      distance k s (encode (binaryEmbed s) A f)) (le_of_eq ?_) ?_
    · exact Fintype.expect_equiv rows.symm _ _ (fun _ ↦ rfl)
    refine Finset.expect_le_expect fun A _ ↦ ?_
    rw [← expectation_const errors (loss k + RecycleVariance.error n A)]
    exact Mini.Remix.Roll.Wet.supported _ fun f hf ↦ compare k s A f fun j ↦
      narrow_support_bound J (f j) (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf j)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (leftover k hr)

theorem average (hr : 3 ≤ rounds k) :
    (expectation (joint k) fun x ↦ distance k x.1 x.2) ≤ price k := by
  rw [LevelAverage.pair]
  exact (Finset.expect_le_expect fun s _ ↦ real k hr s).trans_eq
    (Finset.expect_const Finset.univ_nonempty _)

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelResample
