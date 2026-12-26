import FormalProof4FHE.LWE.GSWOneCircularNativeSpreadCompare

/-! # Restoring the fresh interval and the two original endpoints -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLift
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Flooding the scaled matrix error in the fresh interval -/

section

variable {q u n d m v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "V" => ZMod v
local notation "Q" => ZMod q
local notation "Hmat" => Matrix (Fin d) (Fin m) (ZMod v)
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod v)
local notation "Body" => Fin m → ZMod v
local notation "Err" => Fin n → Fin m → ZMod v
local notation "Seed" => Fin d → Bits n
local notation "words" => Bits n
local notation "noise" f:arg => ProbComp.sampleIID m f
local notation "matrixErr" f:arg => ProbComp.sampleIID n (ProbComp.sampleIID m f)
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Read" => BatchTranscript (ZMod q) n m → Bool
local notation "BigBody" => Fin m → ZMod q
local notation "mag" => LatticeCrypto.centeredRepr
local notation "W" t:arg l:arg => UniformInterval.sample q t l
local notation "Loss" t:arg l:arg a:arg => Reduction.loss m t l a

def inspect (F : Read) (L : Low) (f : BigBody) (A : Mask) (b : Body) :=
  F (widen q L (A,b) f)

theorem noise_shift (F : Read) (t l B : ℕ) (A : Matrix (Fin n) (Fin m) Q)
    (x y : BigBody) (h : ∀ j, (mag (y j)).natAbs ≤ B) :
    |expectation (noise (W t l)) (fun e ↦ flag (F (A,x+y+e) = true)) -
      expectation (noise (W t l)) (fun e ↦ flag (F (A,x+e) = true))| ≤ Loss t l B := by
  have hh := Affine.Lossy.flood t l B x y h (fun b ↦ pure (F (A,b)))
  simpa only [PartialSearch.event,pure_flag] using (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh

omit [NeZero q] [NeZero u] in
theorem high_add (hq : q = u*v) (L : Low) (A : Mask) (b e : Body) :
    (merge q L (A,b+e)).2 = (merge q L (A,b)).2 + high hq ∘ e := by
  funext j
  change ((L.2 j).val:Q) + high hq (b j + e j) =
    ((L.2 j).val:Q) + high hq (b j) + high hq (e j)
  rw [map_add,add_assoc]

omit [NeZero v] in
theorem small_add (s : words) (C : Seed) (H : Hmat) (E : Err) (e : Body) :
    project s C ᵥ* H + e =
      binaryEmbed s ᵥ* NativeSpread.matrix C E H + (e - binaryEmbed s ᵥ* Matrix.of E) := by
  rw [project,vecMul_vecMul,NativeSpread.matrix,vecMul_add]
  abel

theorem small_bound (hq : q = u*v) (η : ProbComp V) (B : ℕ)
    (hη : ∀ x ∈ support η, (mag x).natAbs ≤ B)
    (s : words) (E : Err) (hE : E ∈ support (matrixErr η))
    (e : Body) (he : e ∈ support (noise η)) (j : Fin m) :
    (mag ((high hq ∘ (e - binaryEmbed s ᵥ* Matrix.of E)) j)).natAbs ≤ u * (B + n*B) := by
  refine (HelperEntropy.high_bound hq _).trans (Nat.mul_le_mul_left _ ?_)
  rw [Pi.sub_apply]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    (hη _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ _ he j))
    (HelperEntropy.inner_bound s _ B ?_ _))
  intro i j
  exact hη _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ _ hE i) j)

theorem stability (hq : q = u*v) (F : Read) (L : Low) (d t l B : ℕ)
    (η : ProbComp V) (hη : ∀ x ∈ support η, (mag x).natAbs ≤ B) :
    NativeSpread.Stable (v := v) (noise (W t l)) (inspect F L) d η
      (Loss t l (u * (B + n*B))) := by
  intro E hE C H s e he
  rw [small_add,abs_sub_comm]
  simp only [inspect,NativeResize.widen,high_add hq]
  exact noise_shift F t l _ (HelperEntropy.join q L.1 (NativeSpread.matrix C E H))
    (merge q L (NativeSpread.matrix C E H,binaryEmbed s ᵥ* NativeSpread.matrix C E H)).2 _
    (small_bound hq η B hη s E hE e he)

end

/-! ## The fresh and uniform endpoints across moduli -/

section

variable {q u n d m v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "U" => ZMod u
local notation "Q" => ZMod q
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod v)
local notation "words" => Bits n
local notation "Choice" => Option (Bits n)
local notation "noise" f:arg => ProbComp.sampleIID m f
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Read" => BatchTranscript (ZMod q) n m → Bool
local notation "BigBody" => Fin m → ZMod q
local notation "mag" => LatticeCrypto.centeredRepr
local notation "W" t:arg l:arg => UniformInterval.sample q t l
local notation "Loss" t:arg l:arg a:arg => Reduction.loss m t l a

def residue (q : ℕ) (s : words) (L : Low) : Fin m → ZMod q :=
  (fun j ↦ ((L.2 j).val : ZMod q)) - binaryEmbed s ᵥ* HelperEntropy.low q L.1

theorem residue_bound (s : words) (L : Low) (j : Fin m) :
    (mag (residue q s L j)).natAbs ≤ u + n*u := by
  rw [residue,Pi.sub_apply]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_natCast_natAbs_le _).trans (L.2 j).val_lt.le)
    (HelperEntropy.inner_bound s _ u (fun i j ↦
      (centeredRepr_natCast_natAbs_le _).trans (L.1 i j).val_lt.le) j))

omit [NeZero q] in
theorem residue_eq (hq : q = u*v) (s : words) (L : Low) (A : Mask) :
    (merge q L (A,binaryEmbed s ᵥ* A)).2 =
      binaryEmbed s ᵥ* HelperEntropy.join q L.1 A + residue q s L := by
  rw [HelperEntropy.body_join hq,residue]
  funext j
  change ((L.2 j).val:Q) + high hq ((binaryEmbed s ᵥ* A) j) = _
  simp only [Pi.add_apply,Function.comp_apply,Pi.sub_apply]
  abel

noncomputable def atLow (v : ℕ) [NeZero v] (F : Read) (L : Low) (χ : ProbComp Q) (s : Choice) :=
  expectation (noise χ) fun f ↦ start (v := v) (inspect F L f) s

theorem fair_low (hq : q = u*v) (F : Read) (χ : ProbComp Q) :
    (𝔼 L : Low, atLow v F L χ none) = NativeSpread.uniform F := by
  have hh (f : BigBody) : (𝔼 L : Low, start (v := v) (inspect F L f) none) =
      NativeSpread.uniform F := by
    have ht := NativeResize.widen_uniform hq f (fun X ↦ flag (F X = true))
    rw [NativePad.avg_prod (X := Matrix (Fin n) (Fin m) Q)] at ht
    refine Eq.trans ?_ ht
    apply Finset.expect_congr rfl
    intro L _
    rw [NativePad.avg_prod (X := Mask)]
    rfl
  unfold atLow
  rw [← exchange]
  simp only [hh,expectation_const]

theorem real_low (hq : q = u*v) (F : Read) (s : words) (t l : ℕ) :
    |(𝔼 L : Low, atLow v F L (W t l) (some s)) -
      NativeSpread.fixed (W t l) F (binaryEmbed s)| ≤ Loss t l (u+n*u) := by
  unfold atLow NativeSpread.fixed start
  rw [HelperEntropy.uniform hq,NativePad.avg_prod (X := Matrix (Fin n) (Fin m) U)]
  refine uniform_average _ _ fun c ↦ ?_
  have hc (b : Fin m → U) :
      |expectation (noise (W t l)) (fun f ↦
        𝔼 A : Mask, branch (inspect F (c,b) f) (some s) A) -
        𝔼 A : Mask, expectation (noise (W t l)) fun f ↦ flag
          (F (HelperEntropy.join q c A,binaryEmbed s ᵥ* HelperEntropy.join q c A + f) = true)| ≤
        Loss t l (u+n*u) := by
    rw [exchange]
    refine uniform_average _ _ fun A ↦ ?_
    simp only [NativeSpread.branch_some,inspect,NativeResize.widen,residue_eq hq]
    exact noise_shift F t l _ _ _ _ (residue_bound (q := q) s (c,b))
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin m → U))) Finset.univ_nonempty
    (𝔼 A : Mask, expectation (noise (W t l)) fun f ↦ flag
      (F (HelperEntropy.join q c A,binaryEmbed s ᵥ* HelperEntropy.join q c A + f) = true))]
  exact uniform_average _ _ hc

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLift
