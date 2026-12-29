import FormalProof4FHE.LWE.GSWOneCircularErrorHintsSecurity

/-! # One fresh exact inner product alongside the complete triangular table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExtraSample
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
open IntervalTriangle (Table)

open FirstParity (given)
open FirstSample (gap)
open Tangent.Clique.Direct.Square (mix_score)
open IntervalCover.Circuit.Gates.Decode (budget)
open TableParity (Tags)

open NativePublic (bump)

open ResponsePad (distance blind translated)

open FirstSample (put)
open Sketch (accept)

open FirstMask (draw)

open TaggedExact (table)

open OmitChallenge (compiled)

/-! ## One additional exact inner product without omitting any original column -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y

def combineView (F : Test) : Joint := fun p ↦ F (p.1+p.2)

def addSample (genuine : Bool) (D : Joint) :
    ProbComp Bool := do
  let s ← $ᵗ Ks
  let X ← given χ Z s
  let a ← $ᵗ V
  let u ← $ᵗ R
  D (X,embed a (if genuine then binaryEmbed s ⬝ᵥ a else u))

noncomputable def gap (D : Joint) :=
  |accept (addSample χ Z c true D) - accept (addSample χ Z c false D)|

theorem phase (s : Ks) (a : V) (y : R) :
    (embed a y).2 - binaryEmbed s ᵥ* (embed a y).1 = Pi.single c (y - binaryEmbed s ⬝ᵥ a) := by
  funext j
  by_cases hj : j = c <;> simp [put,hj,vecMul,updateCol_ne]

theorem translate (s : Ks) (a : V) (y : R) (F : Test) :
    score (given χ Z s) (fun X ↦ F (X + embed a y)) =
      score (given χ Z s) (translated c (y-binaryEmbed s ⬝ᵥ a) F) := by
  rw [TableParity.fixed_score,TableParity.fixed_score]
  refine Fintype.expect_equiv (Equiv.addRight (embed a y).1) _ _ fun A ↦ ?_
  refine congrArg (expectation errs) (funext fun f ↦ congrArg (fun X ↦ accept (F X)) ?_)
  change draw s (f+Z s) A + embed a y =
    draw s (f+Z s) (A + (embed a y).1) + bump c (y-binaryEmbed s ⬝ᵥ a)
  refine Prod.ext (by simp [draw,bump]) ?_
  simp only [draw,Prod.snd_add,bump,← phase c s a y,vecMul_add]
  abel

theorem evaluate (genuine : Bool) (F : Test) :
    accept (addSample χ Z c genuine (combineView F)) = 𝔼 s : Ks, 𝔼 a : V, 𝔼 u : R,
      score (given χ Z s) (translated c
        ((if genuine then binaryEmbed s ⬝ᵥ a else u) - binaryEmbed s ⬝ᵥ a) F) := by
  simp only [← translate χ Z c]
  simp only [score,combineView,Sketch.accept,addSample,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.exchange (given _ _ _)]

end

/-! ## Advantage for one appended scalar -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "source" => PackedTriangle.source

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)

theorem real (F : Test) :
    accept (addSample χ Z c true (combineView F)) = score (source χ Z) F := by
  have he : translated c (0:R) F = F := by
    funext X
    rw [translated,show (bump c (0:R) : Tr) = 0 by simp [bump],add_zero]
  rw [evaluate,FirstParity.marginal]
  simp only [ite_true,sub_self,he,Finset.expect_const Finset.univ_nonempty]

theorem uniform (F : Test) :
    accept (addSample χ Z c false (combineView F)) = score (source χ Z) (blind 1 c F) := by
  rw [evaluate,FirstParity.marginal]
  simp only [Bool.false_eq_true,ite_false,blind,mix_score,one_mul]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  exact fun a _ ↦ Fintype.expect_equiv (Equiv.subRight (binaryEmbed s ⬝ᵥ a)) _ _ fun _ ↦ rfl

theorem advantage (F : Test) :
    ExtraSample.gap χ Z c (combineView F) = distance (source χ Z) 1 c F := by
  rw [ExtraSample.gap,real,uniform,distance]

end

/-! ## A circuit for the whole table and one additional pair -/

section

variable {k d n : ℕ}
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "price" => FirstMask.price d n (width k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)

def inputs (k d n : ℕ) :
    Signals (BatchTranscript (ZMod (modulus k)) d n × BatchTranscript (ZMod (modulus k)) d n) :=
  pull Prod.fst (batch (modulus k) d n (width k)) ∪ pull Prod.snd (batch (modulus k) d n (width k))
local notation "wiresPair" => inputs k d n

theorem left : BatchSize wiresPair W Prod.fst 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact Or.inl ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
  intro j
  apply Builds.wires
  rintro _ ⟨u,rfl⟩
  exact Or.inl ⟨_,⟨(none,j,u),rfl⟩,rfl⟩

theorem right : BatchSize wiresPair W Prod.snd 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact Or.inr ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
  intro j
  apply Builds.wires
  rintro _ ⟨u,rfl⟩
  exact Or.inr ⟨_,⟨(none,j,u),rfl⟩,rfl⟩

theorem sum : BatchSize wiresPair W (fun X ↦ X.1 + X.2) (scaleCost W + adder W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    exact (plus hq (left.mask i j) (right.mask i j)).budget (by omega)
  intro j
  exact (plus hq (left.body j) (right.body j)).budget (by omega)

theorem efficient {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture wiresPair (combineView F) (price+a) :=
  NativeCoupled.compose _ (bundle sum) hf

end

/-! ## The full stored game through an appended exact inner product -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "χ" i:arg => narrow (index i)
local notation "regular" => OuterLWE.Secure index aux
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "sig" i:arg => inputs (index i) (aux i) (Nat.choose (aux i) 2)
local notation "Joint" i:arg => (Table i × Table i) → ProbComp Bool
local notation "Vw" i:arg => ViewObserver i
local notation "Emb" i:arg => Fin (aux i) ⊕ Fin (dimension i-aux i) ≃ Fin (dimension i)
local notation "prodTags" => IntervalOrdinary.correction

def Private (Z : Tags) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ c : Cols i, c.val = 0 →
      ∀ D : Joint i, Mixture (sig i) D (P.eval i) →
        ExtraSample.gap (χ i) (Z i) c D ≤ δ i

def Stored := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ F : Vw i, Mixture (StoredParity.Circuit.wires i) F (P.eval i) →
      ∀ (e : Emb i) (c : Cols i), c.val = 0 →
        ExtraSample.gap (χ i) (prodTags i) c (combineView (compiled i e F)) ≤ δ i

theorem one_iff : OmitChallenge.One ↔ Stored := by
  simp only [Stored,advantage,OmitChallenge.One,OmitChallenge.Only]
  rfl

theorem full_iff (hl : regular) : Full ↔ Stored :=
  (OmitChallenge.full_iff hl).trans one_iff

theorem build (i : ℕ) (P : Polynomial ℕ) (F : Vw i)
    (hf : Mixture (StoredParity.Circuit.wires i) F (P.eval i)) (e : Emb i) :
    Mixture (sig i) (combineView (compiled i e F))
      ((FirstMask.budget (NativeTriangle.budget P)).eval i) :=
  budget (efficient (OmitChallenge.efficient i e P F hf))
    (CleanSample.budget_bound i (NativeTriangle.budget P))

theorem sufficient (hl : regular) (hs : Private prodTags) : Full := by
  apply (full_iff hl).mpr
  intro P
  obtain ⟨δ,hd,ht⟩ := hs (FirstMask.budget (NativeTriangle.budget P))
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht] with i hi
  exact ⟨hi.1,fun F hf e c hc ↦ hi.2 c hc _ (build i P F hf e)⟩

theorem triangle (hl : regular) (hs : Private prodTags) : IntervalTriangle.Private := by
  apply ResponsePad.sufficient hl (U := fun _ ↦ ∅) (H := 1) (Eventually.of_forall fun _ ↦ one_dvd _)
  intro P
  obtain ⟨δ,hd,ht⟩ := hs (FirstMask.budget P)
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht] with i hi
  refine ⟨hi.1,fun c hc F hf ↦ ?_⟩
  have he := hi.2 c hc _ (budget (efficient hf) (CleanSample.budget_bound i P))
  rw [advantage] at he
  rw [distance,FixedBlock.empty,FixedBlock.empty]
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.ExtraSample
