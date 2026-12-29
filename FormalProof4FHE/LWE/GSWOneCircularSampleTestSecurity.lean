import FormalProof4FHE.LWE.GSWOneCircularSampleTestParameters

/-! # A weak test on the public shift of one extra noisy response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SampleTest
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
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)
open SampleMix (reader post)
open WideCenter (depth)

/-! ## The two final acceptance probabilities of a compiled reader -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "J" => FreeSet.index k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "H" => (2 : ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3)
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "χ" => narrow (FreeSet.index k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Joint" => SampleMix.Input (FreeSet.index k) (aux k) → ProbComp Bool
local notation "U" => inputs (FreeSet.index k) (aux k)

/-- The stored short table in both branches has the original noise and tags. -/
def game (u : R) := SampleMix.view χ (IntervalOrdinary.correction k) u

noncomputable def gap (D : Joint) := |score (game k 0) D - score (game k H) D|

def votes (r : ℕ) (F : offer) : Joint := reader S t (TriangleWeak.reader k r F)

noncomputable def budget (r : ℕ) (P : Polynomial ℕ) := FirstMask.budget (TriangleWeak.budget r P)

theorem efficient (r : ℕ) (P : Polynomial ℕ) (F : offer) (hf : Mixture (wires k) F (P.eval k)) :
    Mixture U (votes k r F) ((budget r P).eval k) :=
  (fits k (TriangleWeak.budget r P) _ (TriangleWeak.efficient k r P F hf)).1

theorem ordinary (F : Test) :
    |score (game k H) (reader S t F) - score ($ᵗ Tr) F| ≤
      charge k + IntervalOrdinary.bias k (post S t χ H F) := by
  have h := SampleMix.compare S t χ b B (narrow_support_bound J) F
  unfold IntervalOrdinary.bias
  rw [SampleMix.post_uniform]
  exact (abs_sub_le _ _ _).trans (add_le_add h le_rfl)

noncomputable def allowance (r : ℕ) :=
  2^(TriangleWeak.levels k r) * WideCenter.cost k +
    2^(TriangleWeak.levels k r) * IntervalTriangle.cost k

theorem genuine (he : B+2 ≤ S) (hv : B ≤ v) (r : ℕ) (F : offer) :
    |score (game k 0) (votes k r F) -
      score (IntervalTriangle.source k) (TriangleWeak.reader k r F)| ≤ allowance k r := by
  have h := VoteCurve.transport (IntervalTriangle.source k) (TriangleShuffle.reader k F)
    (VoteCurve.toss (honest >>= F) (fair >>= F)) (honest >>= F) (TriangleWeak.levels k r)
    (TriangleShuffle.source k hv F)
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (le_trans (abs_sub_comm _ _).le h))
  refine SampleMix.actual S t χ b B (narrow_support_bound J)
    (TriangleWeak.reader k r F) _ _ fun s e hh ↦ ?_
  exact WideCenter.ballot k F s e (fun j ↦ (hh j).trans (WideCenter.enough k he)) r

theorem compare (he : B+2 ≤ S) (hv : B ≤ v) (r : ℕ) (F : offer) :
    |gap k (votes k r F) - TriangleWeak.outcome k r F| ≤
      allowance k r + (charge k +
        IntervalOrdinary.bias k (post S t χ H (TriangleWeak.reader k r F))) := by
  unfold gap TriangleWeak.outcome IntervalTriangle.difference
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (genuine k he hv r F)
    (ordinary k (TriangleWeak.reader k r F)))

end

/-! ## Weak indistinguishability of just one noisy response beside the original short table -/

section

open TriangleWeak (Weak)

theorem transport {f g δ : ℕ → ℝ} (h : Weak f)
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ha : ∀ᶠ i in atTop, g i - f i ≤ δ i) : Weak g := by
  obtain ⟨a,hh⟩ := h
  refine ⟨a+1,?_⟩
  filter_upwards [hh,ha,IntervalDepth.uniform_rate hd a,eventually_ge_atTop 2] with i hi he ht hm
  have hk : (2:ℝ) ≤ i := by exact_mod_cast hm
  have hu : (i:ℝ)^a*(g i-f i) ≤ 1/2 := by
    refine ((mul_le_mul_of_nonneg_left (he.trans (le_max_left _ _)) (by positivity)).trans ht).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hx : 1/2 ≤ (i:ℝ)^a * (1-g i) := by linarith
  rw [pow_succ',mul_assoc]
  nlinarith only [mul_le_mul hk hx (by norm_num) (by positivity)]

theorem weak_iff {f g δ : ℕ → ℝ}
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ha : ∀ᶠ i in atTop, |f i - g i| ≤ δ i) : Weak f ↔ Weak g := by
  constructor <;> intro h <;> refine transport h hd ?_ <;> filter_upwards [ha] with i hi
  · rw [abs_sub_comm] at hi
    exact (le_abs_self _).trans hi
  · exact (le_abs_self _).trans hi

theorem allowance_small (r : ℕ) : negligible (fun i ↦ ENNReal.ofReal (allowance i r)) := by
  refine negligible_ofReal_add (WideCenter.ballot_small r) ?_
  have h (i : ℕ) : 2^(TriangleWeak.levels i r) ≤ (TriangleWeak.cap r).eval i :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _).trans (TriangleWeak.upper i r)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using!
    TriangleWeak.multiply (TriangleWeak.cap r) h IntervalTriangle.small_cost

abbrev JointReaders := ∀ i, SampleMix.Input (FreeSet.index i) (aux i) → ProbComp Bool
def Fits (P : Polynomial ℕ) (D : JointReaders) :=
  ∀ i, Mixture (inputs (FreeSet.index i) (aux i)) (D i) (P.eval i)

/-- The public shift is on the extra response only. -/
def Private := ∀ (P : Polynomial ℕ) (D : JointReaders), Fits P D →
  Weak (fun i ↦ gap i (D i))

def Compiled (F : Observers) := ∀ r : ℕ, Weak (fun i ↦ gap i (votes i r (F i)))
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Compiled F := by
  rw [TriangleWeak.compiled hl P F hf]
  apply forall_congr'
  intro r
  let G : Readers := fun i ↦ post (WideCenter.radius i) (depth i) (narrow (FreeSet.index i))
    (2^(width (FreeSet.index i) - width (FreeSet.index i)/3)) (TriangleWeak.reader i r (F i))
  have hg : Efficient (budget r P) G := fun i ↦ (fits i (TriangleWeak.budget r P) _
    (TriangleWeak.efficient i r P _ (hf i))).2
  symm
  refine weak_iff (negligible_ofReal_add (allowance_small r)
    (negligible_ofReal_add small (IntervalOrdinary.secure hl _ G hg))) ?_
  filter_upwards [WideCenter.plenty,IntervalTriangle.enough] with i hi hh
  exact compare i hi hh r _

theorem full_iff (hl : regular) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled F :=
  ⟨fun h P F hf ↦ (compiled hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) (ha : Private) : Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff hl).mpr fun P F hf r ↦ ?_⟩
  exact ha (budget r P) (fun i ↦ votes i r (F i)) (fun i ↦ efficient i r P _ (hf i))

end

end FormalProof4FHE.LWE.GSWOneCircular.SampleTest
