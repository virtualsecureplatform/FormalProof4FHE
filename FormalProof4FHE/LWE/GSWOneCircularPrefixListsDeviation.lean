import FormalProof4FHE.LWE.GSWOneCircularPrefixPrivacySecurity

/-! # A conditional bound for a list of readers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrefixLists
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeTriangle (test)
open TriangleCenter (yes)
open NativeBias (uniform_average)
open FreeSet (aux)

open RadixDrift (assemble)

open NativeSpread (SmallCost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi extra)

open OneSquare (term)

open HintPrefix (keep piece)

open HintPrefix (delta)
open PrefixPrivacy (signal)

/-! ## The upper-word comparison at each fixed secret -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "H" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
    width (FreeSet.index k)/3)
local notation "chi" => narrow (FreeSet.index k)
local notation "Read" => OneSquare.Input k → ProbComp Bool
local notation "Data" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) (aux k * aux k)
local notation "A₀" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (aux k * aux k)

noncomputable def wide (r : ℕ) (s : Ks) (F : Read) :=
  𝔼 a, 𝔼 x, yes (HighWord.raw p L S R s a (term k s + delta k r s) x F)

noncomputable def packed (r : ℕ) (s : Ks) (F : Read) :=
  𝔼 a, yes (RadixDrift.sample p L S R (extra F) (RadixDrift.equation s (piece k r s) a))

theorem high (hd : 3 ≤ d) (r : ℕ) (s : Ks) (F : Read) :
    |wide k r s F - packed k r s F| ≤ ProductBaseline.err k := by
  have hl : 0 < L := by positivity
  have hz : hi (term k s + delta k r s) = piece k r s :=
    congrFun (HintPrefix.upper k hd r) s
  unfold wide packed
  rw [← hz,← HighWord.fresh p L S R s _ F]
  refine le_trans ?_ (OneSquare.price k)
  refine uniform_average _ _ fun a ↦ ?_
  rw [← HighWord.add_uniform p L S R s a (term k s + delta k r s)]
  exact uniform_average _ _ fun x ↦ HighWord.fixed p L S R hl s a _ x F

def simulate (F : Read) (X : Data) : ProbComp Bool :=
  RadixDrift.simulate S R (extra F) X

noncomputable def digitTest (r : ℕ) (s : Ks) (F : Read) :=
  expectation (ProbComp.sampleIID L chi) fun e ↦ 𝔼 A : A₀,
    yes (simulate k F (A,binaryEmbed s ᵥ* A + (e + signal (-H) r s)))

theorem middle (r : ℕ) (s : Ks) (F : Read) :
    |packed k r s F - digitTest k r s F| ≤ ProductBaseline.err k := by
  have he : assemble Q (signal (-H) r s) = piece k r s := congrFun (PrefixPrivacy.digits k r) s
  unfold packed digitTest
  rw [← he,← expectation_const (ProbComp.sampleIID L chi)
    (𝔼 a, yes (RadixDrift.sample p L S R (extra F)
      (RadixDrift.equation s (assemble Q (signal (-H) r s)) a)))]
  refine NativeBias.iid_average _ _ _ fun e he ↦ ?_
  have hq : Q = p^L := rfl
  rw [← Fintype.expect_equiv (RadixDrift.uniformMasks hq)
    (fun A ↦ yes (RadixDrift.sample p L S R (extra F)
      (RadixDrift.equation s (assemble Q (signal (-H) r s)) (RadixDrift.vector Q A))))
    _ (fun _ ↦ rfl)]
  exact uniform_average _ _ fun A ↦ RadixDrift.fixed hq S R s A _ e
    (fun j ↦ narrow_support_bound (FreeSet.index k) _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j)) _

end

/-! ## Average absolute deviation within each fixed prefix -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "M" => count k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "H" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
    width (FreeSet.index k)/3)
local notation "chi" => narrow (FreeSet.index k)
local notation "Read" => OneSquare.Input k → ProbComp Bool
local notation "Data" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) (aux k * aux k)

variable {r u : ℕ}

def key (hr : r+u=d) (b : Bits r) (x : Bits u) :=
  Restriction.join (PrefixPrivacy.split hr) Bool (x,b)

noncomputable def discrepancy (r : ℕ) (s : Ks) (F : Read) :=
  |wide k r s F - score ($ᵗ (OneSquare.Input k)) F|

noncomputable def ordinary (r : ℕ) (s : Ks) (F : Read) :=
  |digitTest k r s F - score ($ᵗ Data) (simulate k F)|

theorem deviation (hd : 3 ≤ d) (r : ℕ) (s : Ks) (F : Read) :
    discrepancy k r s F ≤
      (ProductBaseline.err k + ProductBaseline.err k) + ordinary k r s F := by
  unfold discrepancy ordinary simulate
  rw [HighWord.uniform,RadixDrift.uniform (show Q=p^L by rfl)]
  exact (abs_sub_le _ _ _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add (high k hd r s F) (middle k r s F)))
      le_rfl)

theorem bound (hr : r+u=d) (b : Bits r) (P : Polynomial ℕ) {F : Read}
    (hf : Mixture (OneSquare.signals k) F (P.eval k))
    {δ : ℝ} (hc : SmallCost p u M w ((PrefixPrivacy.budget P).eval k) chi δ) :
    (𝔼 x, ordinary k r (key k hr b x) F) ≤ δ := by
  have hp := OneSquare.modulus_eq k
  have hq : Q = p^L := rfl
  have he := RadixDrift.simulate_size hp hq S R _ (OneSquare.put k hf)
  have h := PrefixPrivacy.stage chi (PrefixPrivacy.split hr) hp (ProductBaseline.room k)
    (PrefixPrivacy.patch (-H) (keep r (key k hr b (fun _ ↦ false)))) b he (δ := δ)
    (fun f h ↦ hc f (h.budget (PrefixPrivacy.price k P)))
  simp only [ordinary,key,digitTest,PrefixPrivacy.rows_eq,PrefixPrivacy.real]
  exact h

end

/-! ## Choosing a test after fixing the entire binary secret -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "M" => count k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "chi" => narrow (FreeSet.index k)

variable {r u : ℕ} {J : Type} [Fintype J]

theorem list (hd : 3 ≤ d) (hr : r+u=d) (b : Bits r) (P : Polynomial ℕ)
    (F : J → OneSquare.Input k → ProbComp Bool)
    (hf : ∀ j, Mixture (OneSquare.signals k) (F j) (P.eval k))
    {δ : ℝ} (hc : SmallCost p u M w ((PrefixPrivacy.budget P).eval k) chi δ)
    (pick : Bits u → J) :
    (𝔼 x, discrepancy k r (key k hr b x) (F (pick x))) ≤
      (ProductBaseline.err k + ProductBaseline.err k) + (Fintype.card J:ℝ)*δ := by
  have he (x : Bits u) : discrepancy k r (key k hr b x) (F (pick x)) ≤
      (ProductBaseline.err k + ProductBaseline.err k) +
        ∑ j, ordinary k r (key k hr b x) (F j) := by
    exact (deviation k hd r _ _).trans (add_le_add le_rfl
      (Finset.single_le_sum (f := fun j ↦ ordinary k r (key k hr b x) (F j))
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)))
  refine (Finset.expect_le_expect fun x _ ↦ he x).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_sum_comm]
  refine add_le_add le_rfl ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ bound k hr b P (hf j) hc)

end

end FormalProof4FHE.LWE.GSWOneCircular.PrefixLists
