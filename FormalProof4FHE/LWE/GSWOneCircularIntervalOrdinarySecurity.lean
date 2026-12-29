import FormalProof4FHE.LWE.GSWOneCircularIntervalOrdinaryPrefix

/-! # Single product per response against ordinary binary LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalOrdinary
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open IntervalTriangle (Table signals observer)

section
variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "key" => Bits (aux k)
local notation "Z" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Test" => Table k → ProbComp Bool
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s

def correction (s : key) : Z := Triangle.signal b s

theorem entry (s : key) (i j : Fin d) (hh : i < j) :
    correction k s (Triangle.rank i j hh) =
      -((2:ZMod p)^b * binaryEmbed s i * binaryEmbed s j) :=
  Triangle.signal_rank b s i j hh

noncomputable def gap (F : Test) := |score (IntervalTriangle.source k) F - score (ordinary k) F|

theorem shifted (F : Test) :
    gap k F = |𝔼 s, (score (trial s) (F ∘ PackedOrdinary.shift (correction k s)) -
      score (trial s) F)| := by
  change |score (PackedTriangle.source (narrow J) (correction k)) F -
    score (PackedTriangle.source (narrow J) (0 : key → Z)) F| = _
  rw [PackedOrdinary.tagged,PackedOrdinary.plain,Finset.expect_sub_distrib]

theorem close (F : Test) :
    |IntervalTriangle.difference k F - gap k F| ≤ bias k F := by
  unfold IntervalTriangle.difference gap bias
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

end

def Efficient (P : Polynomial ℕ) (F : Readers) :=
  ∀ i, Mixture (signals i) (F i) (P.eval i)

def Near (F : Readers) := negligible (fun i ↦ ENNReal.ofReal (gap i (F i)))
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

theorem equivalent (hl : regular) (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    negligible (fun i ↦ ENNReal.ofReal (IntervalTriangle.difference i (F i))) ↔ Near F :=
  ActiveSet.negligible_iff (secure hl P F hf) (Eventually.of_forall fun i ↦ close i (F i))

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ observer i (F i)) :=
  (IntervalTriangle.comparison hl P F hf).trans
    (equivalent hl (NativeTriangle.budget P) _ (fun i ↦ IntervalTriangle.efficient i P _ (hf i)))

theorem full_iff (hl : regular) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Near (fun i ↦ observer i (F i)) :=
  ⟨fun hs P F hf ↦ (compiled hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (compiled hl P F hf).mpr (hs P F hf)⟩

def Private := ∀ (P : Polynomial ℕ) (F : Readers), Efficient P F → Near F

theorem private_iff (hl : regular) : IntervalTriangle.Private ↔ Private :=
  ⟨fun hs P F hf ↦ (equivalent hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (equivalent hl P F hf).mpr (hs P F hf)⟩

theorem sufficient (hl : regular) (hs : Private) : Full :=
  IntervalTriangle.sufficient hl ((private_iff hl).mpr hs)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalOrdinary
