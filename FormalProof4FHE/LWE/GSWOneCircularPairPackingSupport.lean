import FormalProof4FHE.LWE.GSWOneCircularPairPackingLines

/-! # Counting how many block averages can change a term -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairPacking
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

open ResponseBasis (Pair reference vector firstLevel)
open LocalLevels (phases)

open BlockMean (Uniform SmallMeans)

/-! ## Nearly the square of the original key length in blocks -/

section

/-- A degree budget below the key length by any fixed positive power. -/
def Range (r : ℕ → ℕ) :=
  ∃ b : ℕ, 0 < b ∧ ∀ᶠ i in atTop, r i ^ b * i ≤ dimension i ^ b

theorem room {j a r : ℕ → ℕ} (h : Valid j a) (hr : Range r) :
    ∀ᶠ i in atTop,
      dimension (j i)*(band i*r i*(dimension (j i)+1)) ≤ dimension i := by
  obtain ⟨b,hb,hu⟩ := hr
  filter_upwards [h.small (4*b),IntervalBits.band_small (4*b),hu,eventually_ge_atTop 1]
    with i hi hh ht hk
  let m := dimension (j i)
  have hm : 0 < m := by unfold m; rw [Correction.Worst.Padding.dim_formula]; positivity
  have hs : (m*(band i*(m+1)))^b ≤ i := by
    apply (Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp
    rw [← pow_mul,Nat.mul_comm b,mul_pow m,mul_pow (band i)]
    have hl := (Nat.pow_le_pow_left (show m ≤ 2 * dimension (j i) by unfold m; omega) _).trans hi
    have hu := (Nat.pow_le_pow_left (show m+1 ≤ 2 * dimension (j i) by change m+1 ≤ 2*m; omega)
      _).trans hi
    refine (Nat.mul_le_mul hl (Nat.mul_le_mul hh hu)).trans ?_
    exact (show i*(i*i) = i^3 by ring).le.trans (Nat.pow_le_pow_right hk (by decide))
  apply (Nat.pow_le_pow_iff_left hb.ne').mp
  change (m*(band i*r i*(m+1)))^b ≤ _
  rw [show m*(band i*r i*(m+1)) = r i * (m*(band i*(m+1))) by ring,mul_pow (r i)]
  exact (Nat.mul_le_mul_left _ hs).trans ht

theorem fourth : Range (fun i ↦ (i+1)^4) := by
  refine ⟨1,by decide,Eventually.of_forall fun i ↦ ?_⟩
  rw [pow_one,pow_one,Correction.Worst.Padding.dim_formula,pow_succ _ 4]
  exact (Nat.mul_le_mul_left _ (Nat.le_succ i)).trans (Nat.le_mul_of_pos_left _ (by decide))

end

/-! ## An exact count for the blocks that can change a term -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d

local notation "Relation" => Finset (Pos × Pos)

/-- Invariance along the public directions on any block missing all indicated pairs.
Other measurements of these responses are unrestricted. -/
def Supported (a : ℕ) (V : Relation) (F : Y → ℝ) :=
  ∀ H : SetK, (∀ p ∈ V, ¬Meets H p) →
    ∀ v u, F (v + BlockMean.lift k H a u) = F v

theorem untouched {a : ℕ} {V : Relation} {F : Y → ℝ} (hf : Supported k a V F)
    {H : SetK} (h : ∀ p ∈ V, ¬Meets H p) :
    BlockMean.average k H a F = F := by
  funext v
  exact (Finset.expect_congr rfl fun u _ ↦ hf H h v u).trans
    (Finset.expect_const Finset.univ_nonempty _)

section

variable {I : Type} [Fintype I]

noncomputable def relevant (H : I → SetK) (a : ℕ) (F : Y → ℝ) :=
  Finset.univ.filter fun i ↦ BlockMean.average k (H i) a F ≠ F

theorem count {H : I → SetK} {m a : ℕ} {V : Relation} {F : Y → ℝ}
    (h : Packing H m) (hf : Supported k a V F) :
    (relevant k H a F).card ≤ V.card := by
  refine (Finset.card_le_card ?_).trans (hits h V)
  intro i hi
  by_contra hn
  exact (Finset.mem_filter.mp hi).2 (untouched k hf (misses hn))

end

def Uses (V : Relation) (F : Y → ℝ) :=
  ∀ v w, (∀ c, ¬ Internal k Finset.univ c → v c = w c) →
    (∀ p ∈ V, ∀ d, v (atPair p.1 p.2 d) = w (atPair p.1 p.2 d)) → F v = F w

theorem outside (H : SetK) (a : ℕ) (u : BlockMean.Coins k H) (c : Col)
    (hc : ¬ Internal k H c) : BlockMean.lift k H a u c = 0 := by
  simp [BlockMean.lift,Finset.sum_apply,ResponseBasis.vector,hc]

theorem supports (a : ℕ) {V : Relation} {F : Y → ℝ} (hf : Uses k V F) :
    Supported k a V F := by
  intro H h v u
  apply hf
  · intro c hc
    have hn : ¬ Internal k H c := by
      rintro ⟨i,j,d,ha,he⟩
      exact hc ⟨i,j,d,⟨Finset.mem_univ _,Finset.mem_univ _,ha.2.2⟩,he⟩
    rw [Pi.add_apply,outside k H a u c hn,add_zero]
  intro p hp d
  have hn : ¬ Internal k H (atPair p.1 p.2 d) := by
    rintro ⟨i,j,t,ha,he⟩
    have he' := congrArg (address k) he
    erw [address_pair,address_pair] at he'
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he') |>.imp_right Prod.mk.inj
    exact h p hp ⟨ha.1,ha.2.1,ha.2.2.1⟩
  erw [Pi.add_apply,outside k H a u _ hn,add_zero]

end

theorem design {j a r : ℕ → ℕ} (h : Valid j a) (hr : Range r) :
    ∀ᶠ i in atTop, ∃ H : Name (band i * r i) → Finset (Fin (dimension i)),
      Packing H (dimension (j i)) ∧
      ∀ (F : Correction.Affine.Body i → ℝ) (ε : ℝ),
        SmallMeans i (a i) F ε (j i) →
        ∀ x v, |BlockMean.average i (H x) (a i) F v| ≤ ε := by
  filter_upwards [room h hr] with i hi
  exact ⟨line hi,pack hi,fun _ _ hf x ↦ common i hf _ (line_size hi x)⟩

end FormalProof4FHE.LWE.GSWOneCircular.PairPacking
