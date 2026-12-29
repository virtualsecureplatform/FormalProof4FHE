import FormalProof4FHE.LWE.GSWOneCircularHiddenHintSecurity

/-! # Conditional prediction scores on a family of shifted hints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintSlices
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)
open IntervalTriangle (Table signals)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Sketch (accept)

open PairSyndrome (hint cut)
open SignedError (symmetric)

open SingleHint (Fits answer)
open HiddenHint (erase success)
open ShiftSecret (deviation)
open HintRank (dimensionOf)
open UnaryHint (Unary)
open Restriction (join)

/-! ## The conditional prediction advantage at a fixed original hint string -/

section

/-! ## Conditional evaluation on one table -/

section
variable (k : ℕ)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "ideal" => ($ᵗ Table k)
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool
local notation "trialS" s:arg => Tangent.Twin.fixed (symmetric (narrow (FreeSet.index k)))
  (Nat.choose (aux k) 2) s
local notation "FunctionOf" => Table k → ℝ

noncomputable def inputLaw (s : Ks) (h : Rows) :=
  (fun X ↦ X + SingleHint.hidden k (hint k s h)) <$> trialS s

noncomputable def gap (h : Rows) (F : FunctionOf) :=
  (𝔼 s, expectation (inputLaw k s h) F) - expectation ideal F

noncomputable def reaction (c : Col) (D : Joint) (h : Rows) : FunctionOf :=
  fun X ↦ accept (D (erase k c h) X)

theorem mean (s : Ks) (h : Rows) (F : Test) :
    expectation (inputLaw k s h) (fun X ↦ accept (F X)) =
      answer k s (hint k s h) F := by
  simp only [inputLaw,SingleHint.answer,score,map_eq_bind_pure_comp,Function.comp_apply,Span.bind_E,
    expectation_pure,PartialSearch.event]
  rfl

theorem ideal_mean (F : Test) :
    expectation ideal (fun X ↦ accept (F X)) = score ideal F := by
  rw [Extrapolate.score,PartialSearch.event]
  rfl

theorem absolute (h : Rows) (F : Test) :
    |gap k h (fun X ↦ accept (F X))| ≤ deviation k h F := by
  simp only [gap,mean,ideal_mean]
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score ideal F),
    ← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem negative (h : Rows) (F : Test) :
    gap k h (fun X ↦ accept (FirstStable.no F X)) = -gap k h (fun X ↦ accept (F X)) := by
  simp only [gap,FirstStable.complement,SquaredBias.expectation_sub,expectation_const,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  ring

theorem condition (D : Joint) :
    SingleHint.real k D - SingleHint.uniform k D =
      𝔼 h, gap k h (fun X ↦ accept (D h X)) := by
  change UnaryHint.view k (cut k) D - _ = _
  simp only [UnaryHint.at_hint,SingleHint.uniform,gap,mean,ideal_mean,
    Finset.expect_sub_distrib]
  rfl

theorem predict (c : Col) (D : Joint) :
    |success k c D - 1/2| ≤ 𝔼 h, |gap k h (reaction k c D h)| := by
  rw [HiddenHint.success,← HiddenHint.ideal k c D,condition]
  apply (Finset.abs_expect_le _ _).trans
  refine Finset.expect_le_expect fun h _ ↦ ?_
  unfold HiddenHint.check reaction
  split
  · exact le_rfl
  rw [negative,abs_neg]

end

end

/-! ## Rank of a prediction rule on a family of shifted hints -/

section

/-! ## Ordinary LWE at fixed tests and a diagonal comparison -/

section
variable (k : ℕ)
local notation "d" => aux k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "S" => signals k
local notation "ideal" => ($ᵗ Table k)
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool
local notation "Form" => Bits (aux k) → Bits (Nat.choose (aux k) 2)
local notation "SliceAt" u:arg => Bits u → Bits (Nat.choose (aux k) 2)

variable {u : ℕ}

def Valid (H : SliceAt u) :=
  ∃ (v : ℕ) (e : Fin u ⊕ Fin v ≃ Fin d) (b : Bits v) (C : Form) (z : Rows),
    Unary k e b C ∧ H = fun x ↦ ShiftSecret.shift k C (join e Bool (x,b)) z

def Bound (u p : ℕ) (δ : ℝ) :=
  ∀ H : SliceAt u, Valid k H → ∀ F : Test, Mixture S F p →
    (𝔼 x, deviation k (H x) F) ≤ δ

noncomputable def integrate {A E I : Type} [Fintype A] [Fintype E]
    (μ : E → I → ProbComp A) (ν : ProbComp A) : (A → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun F x := (𝔼 s, expectation (μ s x) (fun y ↦ F y)) - expectation ν (fun y ↦ F y)
  map_add' F G := by
    funext x
    simp only [Pi.add_apply,expectation_add,Finset.expect_add_distrib]
    abel
  map_smul' a F := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,expectation_const_mul,
      ← Finset.mul_expect,mul_sub]

noncomputable def panel (c : Col) (D : Joint) (H : SliceAt u) (x y : Bits u) :=
  gap k (H y) (reaction k c D (H x))

noncomputable def rank (c : Col) (D : Joint) (H : SliceAt u) :=
  dimensionOf (panel k c D H)

theorem test_rank (c : Col) (D : Joint) (H : SliceAt u) :
    rank k c D H ≤ dimensionOf (reaction k c D ∘ H) :=
  HintRank.compose (reaction k c D ∘ H)
    (integrate (fun s (x : Bits u) ↦ inputLaw k s (H x)) ideal)

theorem diagonal (c : Col) {D : Joint} {p : ℕ} (hd : Fits k D p)
    {δ : ℝ} (hb : Bound k u p δ) {H : SliceAt u} (hh : Valid k H) :
    (𝔼 x, |gap k (H x) (reaction k c D (H x))|) ≤ rank k c D H * δ := by
  apply HintRank.diagonal (panel k c D H)
  intro x
  refine le_trans ?_ (hb H hh _ (hd (erase k c (H x))))
  exact Finset.expect_le_expect fun y _ ↦ absolute k _ _

end

theorem lwe (u : ℕ → ℕ) (hl : OuterLWE.Secure index u) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, Bound i (u i) (P.eval i) (δ i) := by
  obtain ⟨δ,hn,hb⟩ := ShiftSecret.secure u hl P
  refine ⟨δ,hn,fun i H h F hf ↦ ?_⟩
  obtain ⟨v,e,b,C,z,hC,rfl⟩ := h
  exact hb i v e b C hC F hf z

end

end FormalProof4FHE.LWE.GSWOneCircular.HintSlices
