import FormalProof4FHE.LWE.GSWOneCircularSampleTestSecurity

/-! # Erasing one mask row and centering at every short secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenRow
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open VoteCurve (toss)
open TriangleWeak (levels)
open FirstMask (draw)
open SampleMix (fixed)
open CoupledVote (paired actual reference)

/-! ## A uniform mask increment on a single short row -/

section

variable {k d : ℕ}
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "As" => Restriction.Masks (modulus k) d (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "w" => width k
local notation "S" => batch (modulus k) d (Nat.choose d 2) (width k)

def one (p : Fin d) (r : Ys) : As :=
  Matrix.of fun i j ↦ if i = p then r j else 0

def add (p : Fin d) (r : Ys) (X : Tr) : Tr := X + (one p r,0)

def erase (p : Fin d) (D : Test) : Test :=
  OrderRank.chooseTest ($ᵗ Ys) fun r ↦ D ∘ add p r

theorem row (s : Ks) (p : Fin d) (r : Ys) :
    binaryEmbed s ᵥ* one p r = if s p then r else 0 := by
  funext j
  simp only [vecMul,dotProduct,one,Matrix.of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]
  cases h : s p <;> simp [binaryEmbed,h]

theorem entry (s : Ks) (e : Ys) (A : As) (p : Fin d) (r : Ys) :
    add p r (draw s e A) =
      draw s (e - if s p then r else 0) (A + one p r) := by
  refine Prod.ext rfl ?_
  simp only [add,draw,Prod.snd_add,add_zero,vecMul_add,row]
  abel

theorem average (s : Ks) (e : Ys) (p : Fin d) (D : Test) :
    score (fixed s e) (erase p D) =
      𝔼 r : Ys, score (fixed s (e - if s p then r else 0)) D := by
  simp only [fixed,score,erase,OrderRank.chooseTest,map_eq_bind_pure_comp,Function.comp_apply,
    bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (one p r)) _ _ fun A ↦ ?_
  rw [entry]
  rfl

theorem preserves (s : Ks) (e : Ys) (p : Fin d) (hs : s p = false) (D : Test) :
    score (fixed s e) (erase p D) = score (fixed s e) D := by
  simp [average,hs]

theorem uniform (s : Ks) (e : Ys) (p : Fin d) (hs : s p = true) (D : Test) :
    score (fixed s e) (erase p D) = score ($ᵗ Tr) D := by
  rw [average,TableParity.uniform]
  simp only [hs,↓reduceIte,fixed,score,map_eq_bind_pure_comp,Function.comp_apply,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  let E := (Equiv.subLeft e).trans (Equiv.addLeft (binaryEmbed s ᵥ* A))
  exact Fintype.expect_equiv E _ _ fun _ ↦ rfl

theorem cheap (p : Fin d) {D : Test} {a : ℕ} (h : Mixture S D a) :
    Mixture S (erase p D) (FirstMask.price d n w + a) := by
  apply OrderRank.choose_size
  intro r
  exact NativeCoupled.compose _
    (bundle (HintBatches.translate input (one p r,0))) h

end

/-! ## Concentration of the paired test at each fixed auxiliary secret and error vector -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "cost" => IntervalTriangle.cost k
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3

def trial (s : Ks) (e : Ys) := fixed s (e + Triangle.signal b s)

theorem paired_fixed (hv : B ≤ v) (F : offer) (s : Ks) (e : Ys)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B) :
    (expectation (trial k s e) fun X ↦ |yes (paired k F X) - yes (actual k F)|) ≤ cost := by
  apply CoupledVote.average _ (TriangleShuffle.reader k F) (TriangleZero.reader k F)
    (honest >>= F) (zeroView >>= F)
  · rw [trial,fixed,map_eq_bind_pure_comp,Span.bind_E]
    simp only [Function.comp_apply,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    exact TriangleShuffle.real k hv F s e he
  · rw [trial,fixed,map_eq_bind_pure_comp,Span.bind_E]
    simp only [Function.comp_apply,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    exact TriangleZero.arbitrary k F s _ (TriangleZero.signal k s e he)

noncomputable def price (r : ℕ) := 2^(levels k r) * cost

noncomputable def high (r : ℕ) (F : offer) :=
  VoteCurve.curve (levels k r) (yes (toss (actual k F) (reference k F))) (yes (actual k F))

theorem votes (hv : B ≤ v) (r : ℕ) (F : offer) (s : Ks) (e : Ys)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B) :
    |score (trial k s e) (CoupledVote.reader k r F) - high k r F| ≤ price k r :=
  VoteCurve.transport _ (paired k F) _ (actual k F) (levels k r) (paired_fixed k hv F s e he)

theorem source (hv : B ≤ v) (r : ℕ) (F : offer) :
    |score (IntervalTriangle.source k) (CoupledVote.reader k r F) - high k r F| ≤ price k r :=
  VoteCurve.transport _ (paired k F) _ (actual k F) (levels k r) (CoupledVote.source k hv F)

theorem resample (hv : B ≤ v) (r : ℕ) (F : offer) (s : Ks) (e : Ys)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B) :
    |score (trial k s e) (CoupledVote.reader k r F) -
      score (IntervalTriangle.source k) (CoupledVote.reader k r F)| ≤ TriangleWeak.drift k r := by
  have h : TriangleWeak.drift k r = price k r + price k r := by
    simp only [TriangleWeak.drift,price,← two_mul,mul_assoc]
  rw [h]
  exact (abs_sub_le _ _ _).trans (add_le_add (votes k hv r F s e he)
    ((abs_sub_comm _ _).le.trans (source k hv r F)))

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenRow
