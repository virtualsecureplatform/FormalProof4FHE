import FormalProof4FHE.LWE.GSWOneCircularResponseDetailProjection

/-! # Flexible local conditions on the dependence between masks and responses -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseDetail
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

open NativeDiagonal (energy energy_rank energy_mean)
open ResponseBasis (Suffices perPair)
open DigitSlice (avg layer line)

/-! ## Rank or communication only for the projected response -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k

local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "Choices" => Bits (dimension k) → PlantedMasks.Mask k
local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k

def Flat (h : ℕ) (F : Fun) (c : Col) (j : ℕ) :=
  ∃ b, b + 2*h ≤ N ∧ BitPlane.Flat k F c j ((2:ℝ)^b)

theorem flat (h : ℕ) : Suffices k h (Flat k h) := by
  rintro F _ c t ht ⟨b,hb,he⟩ v
  obtain ⟨a,ha,ha'⟩ := BitPlane.envelope k F c ht hb he
  exact (Finset.expect_le_expect (fun s _ ↦ (ha' s).2 (v s))).trans ha

def Rank (h : ℕ) (F : Fun) (c : Col) (j : ℕ) :=
  ∃ b, b + 2*h ≤ N ∧ ∀ A : Choices, BitPlane.Varies k c j A → ∀ y : Replies,
    (Matrix.of (fun s x ↦ F (A x,y s))).rank ≤ 2^b

def Talks (h : ℕ) (F : Fun) (c : Col) (j : ℕ) :=
  ∃ b, b + 2*h ≤ N ∧ ∀ A : Choices, BitPlane.Varies k c j A →
    NativeSparse.Random 1 b (fun (v : Y) x ↦ F (A x,v))

theorem rank (h : ℕ) : Suffices k h (Rank k h) := by
  rintro F hu c t ht ⟨b,hb,he⟩
  apply flat k h F hu c t ht
  refine ⟨b,hb,?_⟩
  intro A ha y
  refine (energy_rank _ (fun _ _ ↦ hu _)).trans ?_
  exact_mod_cast he A ha y

theorem talks (h : ℕ) : Suffices k h (Talks k h) := by
  rintro F hu c t ht ⟨b,hb,he⟩
  exact flat k h F hu c t ht
    ⟨b,hb,fun A ha y ↦ NativeDiagonal.random_energy ((he A ha).pull y id)⟩

def Encoded (h : ℕ) (F : Fun) (c : Col) (j : ℕ) :=
  ∃ b, b + 2*h ≤ N ∧ ∀ A : Choices, BitPlane.Varies k c j A →
    ∃ g : Ks → Bits b, ∀ x x', g x = g x' → ∀ y : Y, F (A x,y) = F (A x',y)

theorem encoded (h : ℕ) : Suffices k h (Encoded k h) := by
  rintro F hu c t ht ⟨b,hb,he⟩
  apply rank k h F hu c t ht
  refine ⟨b,hb,?_⟩
  intro A ha y
  obtain ⟨g,hg⟩ := he A ha
  let f (s : Ks) (u : Bits b) := F (A (Function.invFun g u),y s)
  have heq (s x : Ks) : F (A x,y s) = f s (g x) :=
    hg _ _ (Function.invFun_eq (f := g) ⟨x,rfl⟩).symm _
  simp only [heq]
  simpa using BitPlane.rank_cost f g

end

/-! ## Local conditions on the dependence between masks and responses -/

section

variable (k : ℕ)

local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

/-- These alternatives apply to the contrast between the two values of
the response bit, after averaging its higher bits. -/
def Test (h : ℕ) (F : Fun) (c : Col) (t : ℕ) :=
  Rank k h F c t ∨ Talks k h F c t ∨ Encoded k h F c t ∨
    ResponseBasis.Window k h F c t ∨ ResponseBasis.Typical k h F c t

def Allows (h : ℕ) (F : Fun) (c : Col) (t : ℕ) :=
  Omit k F c t ∨ Test k h F c t ∨ Project k (Test k h) F c t

theorem test (h : ℕ) : Suffices k h (Test k h) :=
  ResponseBasis.alternative k (rank k h) (ResponseBasis.alternative k (talks k h)
    (ResponseBasis.alternative k (encoded k h)
      (ResponseBasis.alternative k (ResponseBasis.window k h) (ResponseBasis.typical k h))))

theorem allows (h : ℕ) : Suffices k h (Allows k h) :=
  ResponseBasis.alternative k (unused k h)
    (ResponseBasis.alternative k (test k h) (project k (test k h)))

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

def Access (j a : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ e : Partition i (j i),
    perPair i (Allows i (band i)) (block i e) (a i) (PairBalance.test i (D i))

theorem security {j a : ℕ → ℕ} (h : Paid j a) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P) (hc : Access j a D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  ResponseBasis.family h (fun i ↦ allows i (band i)) P D hD hc

theorem combined (hl : Hard dimension) :
    Operational.Reusable IntervalCover.noise ∧ Operational.Through IntervalCover.noise 14 ∧
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Access j a D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := Operational.interval_family hl
  obtain ⟨j,a,hm,ht,h⟩ := LocalLevels.growing hl
  exact ⟨hc,hg,j,a,hm,ht,h,security h.paid⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseDetail
