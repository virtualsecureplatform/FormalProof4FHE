import FormalProof4FHE.LWE.GSWOneCircularResponsePadSecurity

/-! # An independent uniform pair in place of one ordinary LWE sample -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponsePad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)
open IntervalTriangle (Table signals)

open FirstParity (given)

open NativePublic (bump)
open FixedBlock (fixed clear)

/-! ## An ordinary LWE sample versus an independent uniform pair -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

open FirstSample (put cut)
local notation "V" => Fin d → ZMod (modulus k)
variable (c : Fin n)

def random (F : Test) (X : Tr) : ProbComp Bool := do
  let a ← $ᵗ V
  let y ← $ᵗ R
  F (put c X a y)

theorem rotate (X : Tr) (a : V) (y u : R) :
    put c X a y + bump c u = put c X a (y+u) := by
  refine Prod.ext (add_zero _) (funext fun i ↦ ?_)
  by_cases h : i = c <;> simp [put,bump,h]

theorem forget (χ : ProbComp R) (s : Ks) (F : Test) (X : Tr) :
    Sketch.accept (FirstSample.next c χ s (blind 1 c F) X) = Sketch.accept (random c F X) := by
  simp only [FirstSample.next,random,blind,Color.mix,translated,one_mul,rotate,Sketch.accept,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  refine (congrArg (expectation χ) (funext fun e ↦ ?_)).trans (expectation_const χ _)
  exact Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ⬝ᵥ a + e)) _ _ fun u ↦ rfl

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
  (U : Finset (Fin d))

def afterHints (realBit : Bool) (F : Test) : ProbComp Bool := do
  let t ← $ᵗ Ks
  let s := clear U t
  let X ← given χ Z s
  if realBit then FirstSample.next c χ s F (cut c X)
  else random c F (cut c X)

theorem actual (hz : ∀ s, Z (clear U s) c = 0) (F : Test) :
    Sketch.accept (afterHints c χ Z U true F) = score (fixed χ Z U) F := by
  rw [FixedBlock.marginal,Sketch.accept,afterHints,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Finset.expect_congr rfl fun s _ ↦ FirstSample.held c χ _ Z (hz s) F

theorem idealized (hz : ∀ s, Z (clear U s) c = 0) (F : Test) :
    Sketch.accept (afterHints c χ Z U false F) = score (fixed χ Z U) (blind 1 c F) := by
  rw [← actual c χ Z U hz]
  simp only [afterHints,Bool.false_eq_true,ite_false,ite_true,Sketch.accept,PartialSearch.event]
  refine congrArg (expectation _) (funext fun s ↦ ?_)
  refine congrArg (expectation _) (funext fun X ↦ ?_)
  exact (forget c χ _ F _).symm

theorem challenge (hz : ∀ s, Z (clear U s) c = 0) (F : Test) :
    distance (fixed χ Z U) 1 c F =
      |Sketch.accept (afterHints c χ Z U true F) - Sketch.accept (afterHints c χ Z U false F)| := by
  rw [distance,actual c χ Z U hz,idealized c χ Z U hz]

end

/-! ## Equivalence to an ordinary challenge with a fixed logarithmic block -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FixedBlock (Blocks)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "χ" i:arg => narrow (index i)
local notation "Z" i:arg => IntervalOrdinary.correction i
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "regular" => OuterLWE.Secure index aux

def Fresh (U : Blocks) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ c : Cols i, c.val = 0 →
      ∀ F : Table i → ProbComp Bool, Mixture (signals i) F (P.eval i) →
        |Sketch.accept (afterHints c (χ i) (Z i) (U i) true F) -
          Sketch.accept (afterHints c (χ i) (Z i) (U i) false F)| ≤ δ i

theorem fresh_iff (U : Blocks)
    (hu : ∀ᶠ i in atTop, ∀ c : Cols i, c.val = 0 → c ∈ FixedBlock.ordinary (U i)) :
    Game U 1 ↔ Fresh U := by
  constructor
  · intro h P
    obtain ⟨δ,hd,ht⟩ := h P
    refine ⟨δ,hd,?_⟩
    filter_upwards [hu,ht] with i hi hv
    refine ⟨hv.1,fun c hc F hf ↦ ?_⟩
    rw [← challenge c _ _ _ (fun s ↦ FixedBlock.clean i (U i) s c (hi c hc))]
    exact hv.2 c hc F hf
  intro h P
  obtain ⟨δ,hd,ht⟩ := h P
  refine ⟨δ,hd,?_⟩
  filter_upwards [hu,ht] with i hi hv
  refine ⟨hv.1,fun c hc F hf ↦ ?_⟩
  change distance _ 1 _ _ ≤ _
  rw [challenge c _ _ _ (fun s ↦ FixedBlock.clean i (U i) s c (hi c hc))]
  exact hv.2 c hc F hf

theorem logarithmic (hl : regular) (H : Steps) (hh : ∀ i, H i ∣ height i) :
    IntervalTriangle.Private ↔ Game FixedBlock.logBlock H := by
  refine private_iff hl _ _ (Eventually.of_forall hh) (Polynomial.X+1) ?_
  refine Eventually.of_forall fun i ↦ ?_
  rw [FixedBlock.logBlock,FixedBlock.card,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i))

theorem ordinary_first : ∀ᶠ i in atTop, ∀ c : Cols i, c.val = 0 →
    c ∈ FixedBlock.ordinary (FixedBlock.logBlock i) := by
  filter_upwards [eventually_ge_atTop 1] with i hi
  have ht : 0 < PrecisionBudget.span i := Nat.le_log_of_pow_le (by decide)
    (by change 2^1 ≤ i+1; omega)
  exact FixedBlock.first i _ fun _ hx ↦ FixedBlock.initial i _ ht hx

theorem triangle_iff (hl : regular) :
    IntervalTriangle.Private ↔ Fresh FixedBlock.logBlock :=
  (logarithmic hl 1 (fun _ ↦ one_dvd _)).trans (fresh_iff _ ordinary_first)

theorem high_iff (hl : regular) :
    Game FixedBlock.logBlock height ↔ Fresh FixedBlock.logBlock :=
  (logarithmic hl height (fun _ ↦ dvd_refl _)).symm.trans (triangle_iff hl)

theorem front (hl : regular) (hp : Fresh FixedBlock.front) : Full :=
  full hl (H := 1) (Eventually.of_forall fun _ ↦ one_dvd _)
    ((fresh_iff _ FixedBlock.delayed_first).mpr hp)

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponsePad
