import FormalProof4FHE.LWE.GSWOneCircularSignedErrorAction

/-! # The stored comparison for an arbitrary bounded auxiliary sampler -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SignedError
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)
open IntervalTriangle (observer)

section
variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Test" => Table k → ProbComp Bool
local notation "χ" => narrow (FreeSet.index k)
local notation "ideal" => ($ᵗ Table k)
local notation "Z" => IntervalOrdinary.correction k
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)

def Bounded (μ : ProbComp R) :=
  ∀ x ∈ support μ, (LatticeCrypto.centeredRepr x).natAbs ≤ B

noncomputable def error (μ : ProbComp R) (F : Test) :=
  |score (PackedTriangle.source μ Z) F - score ideal F|

theorem reduction (he : B ≤ 2^(w/3)) (μ : ProbComp R) (hb : Bounded k μ)
    (F : offer) :
    |adv F - error k μ (observer k F)| ≤
      IntervalTriangle.cost k + IntervalTriangle.baseline k F := by
  rw [IntervalTriangle.cost,add_assoc]
  exact NativeTriangle.compare (IntervalTriangle.split k) (native k) (publicSamples k)
    (width k - w/3) F (IntervalTriangle.small_split k) (IntervalTriangle.large_split k)
    (IntervalTriangle.lift k) (IntervalTriangle.factor k)
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) rfl (radiusAt k) (retries k) B
    (IntervalTriangle.scales k he) μ hb

theorem supported : Bounded k sym := stays χ B (narrow_support_bound J)

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "sym" i:arg => symmetric (narrow (FreeSet.index i))

theorem robust (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (μ : ∀ i, ProbComp (ZMod (modulus (FreeSet.index i)))) (hμ : ∀ᶠ i in atTop, Bounded i (μ i)) :
    DigitSlice.Secure noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (error i (μ i) (observer i (F i)))) := by
  apply ActiveSet.negligible_iff (negligible_ofReal_add IntervalTriangle.small_cost
    (IntervalTriangle.zero_private hl P F hf))
  filter_upwards [IntervalTriangle.enough,hμ] with i hi hb
  exact reduction i hi _ hb _

def Near (F : Readers) := negligible (fun i ↦ ENNReal.ofReal (error i (sym i) (F i)))

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ observer i (F i)) :=
  robust hl P F hf (fun i ↦ sym i) (Eventually.of_forall supported)

theorem full_iff (hl : regular) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Near (fun i ↦ observer i (F i)) :=
  ⟨fun hs P F hf ↦ (compiled hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (compiled hl P F hf).mpr (hs P F hf)⟩

def Private := ∀ (P : Polynomial ℕ) (F : Readers), Efficient P F → Near F

theorem sufficient (hl : regular) (hp : Private) : Full := by
  refine (full_iff hl).mpr fun P F hf ↦ ?_
  exact hp (NativeTriangle.budget P) _ fun i ↦ IntervalTriangle.efficient i P _ (hf i)

end

end FormalProof4FHE.LWE.GSWOneCircular.SignedError
