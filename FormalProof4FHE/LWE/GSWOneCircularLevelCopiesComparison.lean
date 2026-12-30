import FormalProof4FHE.LWE.GSWOneCircularLevelCopiesMixing

/-! # Mean-square comparison with genuinely independent ciphertexts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelCopies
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
open FreeSet (aux)
open TriangleShuffle (masks)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open Mini.Remix.Roll.Wet (swap)

open LevelRegression (mse)

/-! ## Comparison for bounded row tests -/

section
variable (k z m : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Masks" => Recycle.Table (Recycle.Vec (modulus (FreeSet.index k)) (aux k))
  (Nat.choose (aux k) 2)
local notation "Coins" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "Y" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) m
local notation "Ty" => Recycle.Table (Recycle.Vec (modulus (FreeSet.index k)) (aux k)) m
local notation "Ry" => Fin m → ZMod (modulus (FreeSet.index k))
local notation "C₀" => Recycle.Coins (Nat.choose (aux k) 2 - 1) m
local notation "Sel" => Finset (Fin m)
local notation "G" => Recycle.Vec (modulus (FreeSet.index k)) (aux k)
local notation "thin" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k))
local notation "thick" => ProbComp.sampleIID m
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.room k))

def coins : ProbComp (C₀ × Ry) := do
  let t ← $ᵗ C₀
  let e ← thick
  return (t,e)

noncomputable def price :=
  (𝔼 a : Recycle.Table G (n-1), RecycleVariance.error m a) + loss k m

theorem noise_bound (s : Ks) (c : Col) (b : Bool) (a : Masks) (f : Ys) (hf : f ∈ support thin)
    (U : Sel) (t : C₀) (K : Y → ℝ) {v : ℝ} (hv : 0 ≤ v) (h : ∀ X, |K X| ≤ v) :
    (expectation thick fun e ↦
      K (expand k m c U t e (BitScale.input k {c} b (encode (binaryEmbed s) a f)))) ≤
      (expectation thick fun e ↦ K (ideal k m s U b (Recycle.mix a (matrix c U t)) e)) +
        2*v*loss k m := by
  let h' := fun e ↦ K (ideal k m s U b (Recycle.mix a (matrix c U t)) e)
  have he := (abs_expectation_sub_le_two_mul_bound_mul_tvDist _ thick h' v
    (fun _ ↦ h _)).trans (mul_le_mul_of_nonneg_left (smudge k m c U t f hf) (by positivity))
  simp only [map_eq_bind_pure_comp,Function.comp_def,SeedTransform.bind,expectation_pure,h'] at he
  simp only [output]
  exact sub_le_iff_le_add'.mp (abs_le.mp he).2

theorem conditional (s : Ks) (c : Col) (b : Bool) (U : Sel) (K : Y → ℝ)
    {v : ℝ} (hv : 0 ≤ v) (h : ∀ X, |K X| ≤ v) :
    (expectation (fresh s) fun X ↦ expectation (coins k m) fun a ↦
      K (expand k m c U a.1 a.2 (BitScale.input k {c} b X))) ≤
      (𝔼 a : Ty, expectation thick (fun e ↦ K (ideal k m s U b a e))) + 2*v*price k m := by
  let J₀ := fun a ↦ expectation thick fun e ↦ K (ideal k m s U b a e)
  have ht (a : Ty) : |J₀ a| ≤ v := LevelFresh.abs_average thick fun _ ↦ h _
  have hh := masks c U J₀ ht
  unfold price
  rw [mul_add,← add_assoc]
  refine le_trans (b := (𝔼 a : Masks, 𝔼 t : C₀, J₀ (Recycle.mix a (matrix c U t))) +
      2*v*loss k m) ?_ (add_le_add hh le_rfl)
  simp only [Tangent.Twin.fixed,coins,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine le_trans (b := 𝔼 a : Masks, expectation thin fun f ↦ 𝔼 t : C₀,
    expectation thick fun e ↦ K (expand k m c U t e
      (BitScale.input k {c} b (encode (binaryEmbed s) a f)))) (le_of_eq ?_) ?_
  · exact Fintype.expect_equiv rows.symm _ _ fun _ ↦ rfl
  rw [← Finset.expect_const (ι := Masks) Finset.univ_nonempty (2*v*loss k m),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun a _ ↦ ?_
  refine le_trans (b := expectation thin fun _ ↦ 𝔼 t : C₀,
    (J₀ (Recycle.mix a (matrix c U t)) + 2*v*loss k m)) ?_ ?_
  · exact Mini.Remix.Roll.Wet.supported _ fun f hf ↦
      Finset.expect_le_expect fun t _ ↦ noise_bound k m s c b a f hf U t K hv h
  rw [expectation_const,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Preserving a mean-square improvement when only one row carries the bit -/

section
variable (k z m : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Coins" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "Y" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) m
local notation "Ty" => Recycle.Table (Recycle.Vec (modulus (FreeSet.index k)) (aux k)) m
local notation "Ry" => Fin m → ZMod (modulus (FreeSet.index k))
local notation "C₀" => Recycle.Coins (Nat.choose (aux k) 2 - 1) m
local notation "Sel" => Finset (Fin m)
local notation "Scan" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) m →
  (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "thick" => ProbComp.sampleIID m
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.room k))

def sample (U : Sel) : ProbComp (Ks × Bool × Y) := do
  let s ← $ᵗ Ks
  let b ← $ᵗ Bool
  let a ← $ᵗ Ty
  let e ← thick
  return (s,b,ideal k m s U b a e)

noncomputable def risk (U : Sel) (V : Scan) :=
  expectation (sample k m U) fun x ↦ (LevelRegression.residual k z x.1 x.2.1 (V x.2.2):ℝ)^2

noncomputable def simulate (c : Col) (U : Sel) (V : Scan) (a : C₀ × Ry) (X : Tr) :=
  V (expand k m c U a.1 a.2 X)

theorem bounded (s : Ks) (b : Bool) (y : Row) :
    |(LevelRegression.residual k z s b y:ℝ)^2| ≤ P₀^2 := by
  rw [abs_pow,LevelRegression.residual,LatticeCrypto.centeredRepr_eq_valMinAbs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have ht (x : R) : |x.valMinAbs| ≤ (p:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (ZMod.natAbs_valMinAbs_le x).trans (Nat.div_le_self _ _)
  exact_mod_cast ht _

theorem comparison (c : Col) (U : Sel) (V : Scan) :
    (expectation (coins k m) fun a ↦ mse k z {c} (simulate k m c U V a)) ≤
      risk k z m U V + 2*P₀^2*price k m := by
  let J₀ := fun (s : Ks) (b : Bool) (X : Y) ↦ (LevelRegression.residual k z s b (V X):ℝ)^2
  have he (s : Ks) (b : Bool) := conditional k m s c b U (J₀ s b)
    (sq_nonneg P₀) (fun X ↦ bounded k z s b (V X))
  have hh := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun b _ ↦ he s b
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hh
  unfold LevelRegression.mse
  rw [swap]
  simp only [risk,sample,LevelRegression.sample,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact hh

theorem fixed (c : Col) (U : Sel) (V : Scan) :
    ∃ a, mse k z {c} (simulate k m c U V a) ≤ risk k z m U V + 2*P₀^2*price k m := by
  obtain ⟨a,h⟩ := LevelAverage.below (coins k m)
    (fun a ↦ mse k z {c} (simulate k m c U V a))
  exact ⟨a,h.trans (comparison k z m c U V)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelCopies
