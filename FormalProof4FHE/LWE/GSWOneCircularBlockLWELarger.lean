import FormalProof4FHE.LWE.GSWOneCircularBlockLWEPad

/-! # Increasing the dimension in the outer binary LWE assumption -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockLWE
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
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open IntervalCover.Circuit.Gates.Decode (queryPoly)

section
variable {q d n m l w : ℕ} [NeZero q]
variable (η : ProbComp (ZMod q))
variable (e : Fin d ⊕ Fin l ≃ Fin n)
local notation "Check" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "unif" => ($ᵗ (BatchTranscript (ZMod q) n m))
local notation "trial" => Tangent.Twin.fixed η m
local notation "Wires" => batch q n m w
local notation "smallBatch" => BatchTranscript (ZMod q) d m
local notation "smallGate" => batch q d m w
local notation "fair" => ($ᵗ (BatchTranscript (ZMod q) d m))
local notation "law" a:arg => LearningWithErrors.distr (binary a m η)

theorem average (F : Check) : score (law n) F = 𝔼 s, score (trial s) F := by
  have hr : evalDist (law n >>= F) = evalDist (do
        let s ← $ᵗ Bits n
        trial s >>= F) := by
    simp only [LearningWithErrors.distr,binary,embeddedBatchProblem,Tangent.Twin.fixed,
      bind_assoc]
    rw [evalDist_bind_bind_swap]
  unfold score
  rw [probOutput_congr rfl hr,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]

theorem comparison (F : Check) :
    LearningWithErrors.realAdvantage (binary n m η) F = |score (law n) F - score unif F| := by
  rw [advantage_eq_boolDistAdvantage]
  have hu : LearningWithErrors.uniformDistr (binary n m η) = unif :=
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _
  change |score (law n) F - score (LearningWithErrors.uniformDistr (binary n m η)) F| = _
  rw [hu]

theorem reduce (hq : q = 2^w) {a : ℕ} {F : Check} (hf : Mixture Wires F a)
    {δ : ℝ} (hb : ∀ f : smallBatch → Bool, Builds smallGate {f} ((n+1)*m*w*adder w+a) →
      LearningWithErrors.realAdvantage (binary d m η) (fun x ↦ pure (f x)) ≤ δ)
    (e : Fin d ⊕ Fin l ≃ Fin n) :
    LearningWithErrors.realAdvantage (binary n m η) F ≤ δ := by
  rw [comparison,average,split e,
    ← Finset.expect_const (ι := Bits l) Finset.univ_nonempty (score unif F),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  simp only [pad_real η e b,pad_fair e b,← average]
  obtain ⟨f,hs,ht⟩ := NativeHints.for_class _ (pad_gate e hq b hf)
    (fun _ : Unit ↦ law d) (fun _ ↦ fair) {()}
  simp only [Finset.sum_singleton] at ht
  exact ht.trans ((comparison η _).symm.le.trans (hb _ hs))

def coords (hd : d ≤ n) : Fin d ⊕ Fin (n-d) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

open IntervalCover.Circuit.Gates.Decode (query_eval queryCost)

theorem overhead (i : ℕ) (P : Polynomial ℕ) {m : ℕ} (hm : m ≤ count i) :
    (aux i+1)*m*width (FreeSet.index i)*adder (width (FreeSet.index i))+P.eval i ≤
      (queryPoly P).eval i := by
  rw [query_eval,queryCost]
  refine le_trans ?_ (Nat.le_succ _)
  have hd := IntervalTriangle.room i
  have hw := (IntervalTriangle.widths i).2.2
  unfold adder
  gcongr

theorem larger {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    (hd : ∀ᶠ i in atTop, D i ≤ aux i) : regular := by
  intro P f hf
  choose g hg ht using OuterLWE.maximum FreeSet.index D (queryPoly P + queryPoly P)
  refine negligible_of_eventuallyLE ?_ (hl _ g hg)
  filter_upwards [hd] with i hi
  apply ENNReal.ofReal_le_ofReal
  refine reduce (narrow (FreeSet.index i)) (w := width (FreeSet.index i)) (by unfold modulus; rfl)
    (RequestGates.pure_random (hf i) le_rfl) (fun a ha ↦ ht i a (ha.budget ?_)) (coords hi)
  rw [Polynomial.eval_add,Nat.mul_add,add_mul,add_mul]
  have he := overhead i P (m := count i) le_rfl
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockLWE
