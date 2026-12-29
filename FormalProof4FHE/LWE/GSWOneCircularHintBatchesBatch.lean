import FormalProof4FHE.LWE.GSWOneCircularPairSyndromeSecurity

/-! # Simulating both affine tables in a single ordinary LWE trial -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintBatches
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
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstMask (draw)
open Sketch (accept)

open PairSyndrome (tag offset other independent)

/-! ## Simultaneous public translations of two independent batches -/

section
variable {k d n : ℕ}
local notation "Ks" => Bits d
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
variable (χ : ProbComp (ZMod (modulus k)))
local notation "errs" => ProbComp.sampleIID n χ
local notation "trial" s:arg => Tangent.Twin.fixed χ n s
local notation "Funs" => BatchTranscript (ZMod (modulus k)) d n →
  BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
variable {m : ℕ} (h : n+n ≤ m)
local notation "Big" => BatchTranscript (ZMod (modulus k)) d m
local notation "big" s:arg => Tangent.Twin.fixed χ m s

def adjust (U V : Tr) (F : Funs) : Funs := fun X Y ↦ F (X+U) (Y+V)

noncomputable def fair (F : Funs) := 𝔼 X, 𝔼 Y, accept (F X Y)

theorem fixed (s : Ks) (U : Tr) (F : Tr → ℝ) :
    (expectation (trial s) fun X ↦ F (X+U)) =
      expectation errs fun f ↦ 𝔼 A, F (draw s (f + ProjectedTags.phase s U) A) := by
  simp only [Tangent.Twin.fixed,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.exchange]
  refine Fintype.expect_equiv (Equiv.addRight U.1) _ _ fun A ↦
    congrArg (expectation errs) (funext fun f ↦ congrArg F ?_)
  refine Prod.ext rfl ?_
  simp only [draw,Prod.snd_add,ProjectedTags.phase,Equiv.coe_addRight,vecMul_add]
  abel

theorem actual (s : Ks) (U V : Tr) (F : Funs) :
    score (big s) (AnchoredHint.restrictTo h (adjust U V F)) =
      PairSyndrome.joint χ s (ProjectedTags.phase s U) (ProjectedTags.phase s V) F := by
  rw [AnchoredHint.real]
  change (expectation (trial s) fun X ↦ score (trial s) (F (X+U) ∘ (·+V))) = _
  rw [fixed χ s U (fun X ↦ score (trial s) (F X ∘ (·+V)))]
  have he (X : Tr) : score (trial s) (F X ∘ (·+V)) =
      expectation errs fun f ↦ 𝔼 A, accept (F X (draw s (f + ProjectedTags.phase s V) A)) := by
    unfold score
    rw [PartialSearch.event]
    exact fixed χ s V fun Y ↦ accept (F X Y)
  simp only [he, PairSyndrome.joint, HelperEntropy.exchange]

theorem uniform (U V : Tr) (F : Funs) :
    score ($ᵗ Big) (AnchoredHint.restrictTo h (adjust U V F)) = fair F := by
  rw [AnchoredHint.random]
  simp only [score, PartialSearch.event, SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight U) _ _ fun _ ↦
    Fintype.expect_equiv (Equiv.addRight V) _ _ fun _ ↦ rfl

end

/-! ## Accounting for both tables in the ordinary LWE circuit -/

section
variable {k d n : ℕ}
local notation "Ks" => Bits d
local notation "Rows" => Bits n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
variable (χ : ProbComp (ZMod (modulus k)))
local notation "Funs" => BatchTranscript (ZMod (modulus k)) d n →
  BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
variable {m : ℕ} (h : n+n ≤ m)
local notation "digits" => batch (modulus k) d m (width k)
local notation "price" => FirstMask.price d n (width k)
local notation "w" => width k
local notation "pairSig" => ExtraSample.inputs k d n
local notation "unitCost" => scaleCost (width k) + adder (width k)

theorem translate {X : Type} {U : Signals X} {A : X → Tr} (hA : BatchSize U w A 0) (B : Tr) :
    BatchSize U w (fun x ↦ A x + B) unitCost := by
  have hq : modulus k = 2^w := by unfold modulus; rfl
  constructor
  · intro i j
    exact (plus hq (hA.mask i j) (constant (B.1 i j))).budget (by omega)
  intro j
  exact (plus hq (hA.body j) (constant (B.2 j))).budget (by omega)

theorem build (U V : Tr) {a : ℕ} {F : Funs} (hf : Mixture pairSig (Function.uncurry F) a) :
    Mixture digits (AnchoredHint.restrictTo h (adjust U V F)) (price + price + a) :=
  NativeCoupled.compose _ (NativeCoupled.pair _ _
    (bundle (translate (AnchoredHint.select (fun c ↦ Fin.castLE h (Fin.castAdd n c))) U))
    (bundle (translate (AnchoredHint.select (fun c ↦ Fin.castLE h (Fin.natAdd n c))) V))) hf
end

section
variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "χ" => narrow (FreeSet.index k)
local notation "M" => count k
local notation "pairSig" => ExtraSample.inputs (FreeSet.index k) (aux k) (Nat.choose (aux k) 2)
local notation "Funs" => Table k → Table k → ProbComp Bool
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ

theorem room : n+n ≤ M := by
  have h := Nat.choose_le_choose 2 (Nat.le_succ d)
  exact (Nat.add_le_add h h).trans (AnchoredHint.room k d (IntervalTriangle.room k))

theorem fixed_coins {L : Type} [Fintype L] (z : Ks → L) (F : L → Funs)
    (t : Rows) {P : Polynomial ℕ} {δ : ℝ}
    (hf : ∀ i, Mixture pairSig (Function.uncurry (F i)) (P.eval k))
    (hc : cost ((FirstMask.budget P).eval k) δ) :
    (𝔼 s, |PairSyndrome.joint χ s (tag k s t) (tag k s (other k t)) (F (z s)) -
      fair (F (z s))|) ≤ Fintype.card L * δ := by
  let U := offset k t
  let V := offset k (other k t)
  have hp := FirstMask.bound k P
  unfold FirstMask.gates at hp
  have he := IntervalOrdinary.labeled k z (fun i ↦
    AnchoredHint.restrictTo (room k) (adjust U V (F i)))
    (y := (FirstMask.budget P).eval k) (fun i ↦
      TableMoment.grow (build (room k) U V (hf i)) (by omega)) hc
  simp only [actual, uniform] at he
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.HintBatches
