import FormalProof4FHE.LWE.GSWOneCircularIntervalTriangleParameters

/-! # The full interval game and the compiled triangular observer -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalTriangle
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
open StoredParity.Circuit.Correction.Worst.Padding
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux rounds)

/-! ## The total loss is negligible at the outer parameter -/

section
variable (k : ℕ)
local notation "M" => count k
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "r" => width (FreeSet.index k) / 3
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "C_T" => Recycle.cost (Nat.choose (aux k) 2) (count k)
local notation "sizeCol" => Fintype.card (Recycle.Col (2^(width (FreeSet.index k)/3)) (aux k))
local notation "rate" => (count k : ℝ) * (1/2:ℝ)^(width (FreeSet.index k)/3)

noncomputable def cost := NativeTriangle.realCost v u d M rad retry B a + C_T sizeCol

theorem estimate (hr : 1 ≤ rounds k) : cost k ≤
    ((NativeTriangle.cap.eval k : ℕ) : ℝ) * IntervalBits.loss k r + rate +
      IntervalBits.loss k r + rate := by
  obtain ⟨hc,hv⟩ := rates k hr
  exact add_le_add (add_le_add (add_le_add (flood k) hv) le_rfl) hc

theorem rounding : negligible
    (fun i ↦ ENNReal.ofReal (IntervalBits.loss i (width (FreeSet.index i)/3))) := by
  refine negligible_of_eventuallyLE ?_
    (scaled rowPolynomial (scaled (IntervalBits.factor + 2) decay))
  filter_upwards [IntervalCover.eventually_ready] with i hi
  rw [rowPolynomial_eval]
  have ht := widths i
  exact ENNReal.ofReal_le_ofReal (IntervalBits.loss_bound i hi (by omega))

theorem small_cost : negligible (fun i ↦ ENNReal.ofReal (cost i)) := by
  have hr := scaled rowPolynomial decay
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (negligible_ofReal_add (scaled NativeTriangle.cap rounding) hr) rounding) hr)
  filter_upwards [FreeSet.ready] with i hi
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal (estimate i hi.2.1)

end

/-! ## From the full stored interval key to a short triangular table -/

section
variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "E" => split k
local notation "Tr" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) (Nat.choose (aux k) 2)
local notation "small" => batch (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
  (width (FreeSet.index k))
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (noise k)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

open FormalProof4FHE.BlockBinary
abbrev Table := Tr
abbrev signals := small

def source : ProbComp (Table k) := Triangle.source b (narrow J) d

def observer (F : offer) : Table k → ProbComp Bool :=
  NativeTriangle.reader E g pub a F l u v rad retry

noncomputable def difference (F : Table k → ProbComp Bool) :=
  |score (source k) F - score ($ᵗ Table k) F|

noncomputable def baseline (F : offer) := |score zeroView F - score fair F|

theorem finite (he : B ≤ v) (F : offer) :
    |adv F - difference k (observer k F)| ≤ cost k + baseline k F := by
  rw [cost,add_assoc]
  exact NativeTriangle.compare E g pub a F (small_split k) (large_split k)
    (lift k) (factor k) (pow_dvd_pow 2 (widths k).1) rfl rad retry B (scales k he)
    (narrow J) (narrow_support_bound J)

theorem zero_private (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    negligible (fun i ↦ ENNReal.ofReal (baseline i (F i))) := by
  obtain ⟨ε,he,hc⟩ := OuterLWE.family hl P
  refine negligible_of_eventuallyLE ?_ (IntervalFifteen.price_small he)
  filter_upwards [FreeSet.ready] with i hi
  exact ENNReal.ofReal_le_ofReal (ActiveSet.zero_score i hi _ P (hf i) (hc i))

theorem comparison (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (difference i (observer i (F i)))) := by
  apply ActiveSet.negligible_iff (negligible_ofReal_add small_cost (zero_private hl P F hf))
  filter_upwards [enough] with i hi
  exact finite i hi _

theorem full_iff (hl : regular) : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      negligible (fun i ↦ ENNReal.ofReal (difference i (observer i (F i)))) :=
  ⟨fun hs P F hf ↦ (comparison hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (comparison hl P F hf).mpr (hs P F hf)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalTriangle
