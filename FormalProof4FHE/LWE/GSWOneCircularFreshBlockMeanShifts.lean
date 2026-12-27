import FormalProof4FHE.LWE.GSWOneCircularRareShiftEstimate

/-! # Public changes to pairs with the original fresh sampler -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshBlockMean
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

open NativeHints (upperPart lowerPart adjust record body observeBody)
open NativeBlock (Price Apart Consistent Few shortfall)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## Changing the upper product signals in the original fresh game -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "RingK" => ZMod (modulus k)
local notation "SetK" => Finset (Fin (dimension k))

local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "z" => (2 : ZMod (modulus k))

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

noncomputable def shift (T : SetK) (u : Table) (c : Col) : RingK :=
  match address k c with
  | none => 0
  | some (i,j,d) =>
    if PairPacking.Meets T (i,j) ∧ cutoff k ≤ d.val then
      z^d.val * u (min i j,max i j) else 0

theorem add (T : SetK) (u w : Table) :
    shift k T (u+w) = shift k T u + shift k T w := by
  funext c
  rw [Pi.add_apply]
  unfold shift
  cases address k c with
  | none => simp
  | some p =>
    obtain ⟨i,j,d⟩ := p
    simp only [Pi.add_apply,mul_add]
    split <;> simp

def coeff (s : Ks) (p : Pos × Pos) : RingK := if s p.1 ∧ s p.2 then -1 else 0

theorem coeff_pair (s : Ks) (i j : Pos) :
    coeff k s (min i j,max i j) = if s i ∧ s j then -1 else 0 := by
  rcases le_total i j with h|h
  · simp [coeff,min_eq_left h,max_eq_right h]
  simp [coeff,min_eq_right h,max_eq_left h,and_comm]

theorem upper (T : SetK) (s : Ks) : upperPart k T s = shift k T (coeff k s) := by
  funext c
  refine NativePad.columns k (P := fun c ↦ upperPart k T s c = shift k T (coeff k s) c)
    ?_ ?_ c
  · intro i
    simp [shift,address_public,NativeHints.upper_public]
  intro i j d
  cases j using Fin.cases with
  | zero =>
    rw [NativeHints.upper_elsewhere k T s (i,0) d (by simp [NativeHints.internal])]
    simp [shift,address_body]
  | succ j =>
    by_cases h : PairPacking.Meets T (i,j)
    · obtain ⟨hi,hj,hn⟩ := h
      erw [NativeHints.upper_pair k T s i j d hi hj hn,shift,address_pair]
      simp only [PairPacking.Meets,hi,hj,true_and,coeff_pair]
      split_ifs <;> simp_all
    have hn : ¬NativeHints.internal k T (i,j.succ) := by
      simpa [NativeHints.internal,PairPacking.Meets] using h
    erw [NativeHints.upper_elsewhere k T s _ d hn,shift,address_pair]
    simp [h]

end

/-! ## The lower-level comparison is uniform over every other offset -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "pub" => publicSamples k
local notation "SetK" => Finset (Fin (dimension k))
local notation "χ" => fresh k
local notation "adj" => IntervalDepth.observe k (fresh k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

local notation "pen" => NativeHints.penalty k

noncomputable def test (D : O) (s : Ks) (v : Y) := adj D s (sig s + v) - adj D s 0

noncomputable def profile (D : O) (v : Y) := 𝔼 s, test k D s v

theorem original (D : O) : adv D = |profile k D 0| := by
  change |score (GSWOneCircular.real (native k) N pub χ) D -
    score (GSWOneCircular.zero (native k) N pub χ) D| = _
  rw [IntervalDepth.real_law,IntervalDepth.zero_law,← Finset.expect_sub_distrib]
  simp only [IntervalDepth.real_signal,profile,test,add_zero]
  rfl

theorem score_eq (D : O) (s : Ks) (v : Y) : adj D s v = observeBody k D s v := by
  have he := IntervalDepth.translate k χ D s 0 v
  rw [neg_zero,vecMul_zero,zero_add,NativeResize.query_fresh] at he
  exact he.symm

theorem discard (D : O) (T : SetK) (s : Ks) (v : Y) :
    |adj D s (sig s + v) - adj D s (body k T s + upperPart k T s + v)| ≤ pen := by
  rw [score_eq,score_eq,NativeHints.decomposition k T s,add_right_comm _ (lowerPart k T s),
    NativeHints.body_formula,NativeHints.body_formula]
  apply PlantedMasks.uniform_bound
  intro A
  unfold NativeHints.trial
  rw [← add_assoc (binaryEmbed s ᵥ* A)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Correction.Affine.Lossy.flood _ _ _ _ _ (NativeHints.lower_bound k T s)
      (fun b ↦ D (save (A,b))))

theorem absorb (D : O) (T : SetK) (s : Ks) (v : Y) :
    (𝔼 b, adj D s (body k T s + upperPart k T s + (v + shift k T b))) =
      𝔼 b, adj D s (body k T s + (v + shift k T b)) := by
  refine Fintype.expect_equiv (Equiv.addLeft (coeff k s)) _ _ fun b ↦ ?_
  rw [Equiv.coe_addLeft,add,upper]
  congr 1
  abel

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshBlockMean
