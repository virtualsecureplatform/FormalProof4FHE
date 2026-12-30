import FormalProof4FHE.LWE.GSWOneCircularGroupPadSecurity

/-! # Translating a fresh ordinary batch under the same secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseBatch
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open TriangleCenter (yes)
open FreeSet (aux)

open UniversalShuffle (price)
open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (firstCols)
open GSWQuadraticPreimage (splitEquiv)
open NativeSpread (SmallCost)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)

/-! ## Independent ordinary samples for the mask of a translated table -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "M" => count k
local notation "unif" => ($ᵗ IntervalTriangle.Table k)
local notation "χ" => narrow (FreeSet.index k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "pair" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k)
  (Nat.choose (aux k) 2 + Nat.choose (aux k) 2)
local notation "both" => splitEquiv (ZMod (modulus (FreeSet.index k))) (aux k)
  (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)
local notation "source" => LearningWithErrors.distr (GSWOneCircular.binary (aux k)
  (Nat.choose (aux k) 2 + Nat.choose (aux k) 2) (narrow (FreeSet.index k)))

def add (U : Tr → Tr) (X : pair) := (both X).2 + U (both X).1

/-- The two batches share only the secret. The first batch programs a
translation on the second. -/
def law (U : Tr → Tr) : ProbComp Tr := do
  let s ← $ᵗ Ks
  let X ← trial s
  let Y ← trial s
  pure (Y + U X)

theorem real (U : Tr → Tr) (G : Test) :
    score (law k U) G = score source (G ∘ add k U) := by
  have h := Tangent.Twin.real χ (fun X Y ↦ G (Y + U X))
  unfold LearningWithErrors.realExperiment at h
  change score _ _ = score _ (Tangent.Twin.run (fun X Y ↦ G (Y + U X)))
  rw [score,score,probOutput_congr rfl h]
  simp only [law,bind_assoc,LawfulMonad.pure_bind]

theorem uniform (U : Tr → Tr) (G : Test) : score ($ᵗ pair) (G ∘ add k U) = score unif G := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine (Fintype.expect_equiv both _ (fun P ↦ yes (G (P.2 + U P.1))) (fun _ ↦ rfl)).trans ?_
  rw [NativePad.avg_prod]
  conv_rhs => rw [← Finset.expect_const (ι := Tr) Finset.univ_nonempty
    (𝔼 Y : Tr, (probOutput (G Y) true).toReal)]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  exact Fintype.expect_equiv (Equiv.addRight (U X)) _ _ (fun _ ↦ rfl)

theorem length : n + n ≤ M := by
  have hn := Nat.choose_le_choose 2 (Nat.le_succ d)
  exact (Nat.add_le_add hn hn).trans (AnchoredHint.room k _ (IntervalTriangle.room k))

end

/-! ## Compiling the public translation with one full adder per word -/

section
variable {q d n w a : ℕ}
local notation "half" => splitEquiv (ZMod q) d n n
local notation "Tr" => BatchTranscript (ZMod q) d n
local notation "W" => batch q d n w
local notation "V" => batch q d (n+n) w

theorem sum {X : Type} (hq : q = 2^w) (F G : X → Tr) :
    Builds (pull F W ∪ pull G W) (pull (fun x ↦ F x + G x) W)
      ((d+1)*n*w*adder w) := by
  let S := pull F W ∪ pull G W
  have read (H : X → Tr) (h : pull H W ⊆ S) : BatchSize S w H 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact h ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
    intro j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact h ⟨_,⟨(none,j,u),rfl⟩,rfl⟩
  have hf := read F Set.subset_union_left
  have hg := read G Set.subset_union_right
  refine bundle ⟨fun i j ↦ ?_,fun j ↦ ?_⟩
  · simpa only [zero_add] using! plus hq (hf.mask i j) (hg.mask i j)
  simpa only [zero_add] using! plus hq (hf.body j) (hg.body j)

theorem wire (hq : q = 2^w) {U : Tr → Tr} (hu : Builds W (pull U W) a) :
    Builds V (pull (fun x ↦ (half x).2 + U (half x).1) W)
      (a + (d+1)*n*w*adder w) := by
  have hl : Builds V (pull (fun X ↦ (half X).1) W) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,t⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.castAdd n j,t),by cases i <;> rfl⟩
  have hr : Builds V (pull (fun X ↦ (half X).2) W) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,t⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.natAdd n j,t),by cases i <;> rfl⟩
  have h := hl.series (hu.subst (fun X ↦ (half X).1))
  have he : pull (fun X ↦ (half X).1) (pull U W) =
      pull (fun X ↦ U (half X).1) W := by
    simp only [pull,Set.image_image,Function.comp_def]
  rw [he,zero_add] at h
  simpa only [zero_add] using (hr.parallel h).series
    (sum hq (fun X ↦ (half X).2) (fun X ↦ U (half X).1))

end

/-! ## Ordinary LWE bounds every polynomial translation on the first batch -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "unif" => ($ᵗ IntervalTriangle.Table k)
local notation "W" => IntervalTriangle.signals k
local notation "χ" => narrow (FreeSet.index k)
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "pair" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k)
  (Nat.choose (aux k) 2 + Nat.choose (aux k) 2)
local notation "source" => LearningWithErrors.distr (GSWOneCircular.binary (aux k)
  (Nat.choose (aux k) 2 + Nat.choose (aux k) 2) (narrow (FreeSet.index k)))
local notation "price" y:arg δ:arg => SmallCost (modulus (FreeSet.index k)) (aux k)
  (count k) (width (FreeSet.index k)) y (narrow (FreeSet.index k)) δ
local notation "V" => batch (modulus (FreeSet.index k)) (aux k)
  (Nat.choose (aux k) 2 + Nat.choose (aux k) 2) (width (FreeSet.index k))
local notation "budget" C:arg P:arg => Polynomial.eval k (C + queryPoly P)

theorem compile {U : Tr → Tr} {G : Test} (C P : Polynomial ℕ)
    (hu : Builds W (pull U W) (C.eval k)) (hg : Mixture W G (P.eval k)) :
    Mixture V (G ∘ add k U) (budget C P) := by
  have ht := wire (show p = 2^w by unfold modulus; rfl) hu
  have hd := IntervalTriangle.room k
  have hn := IntervalOrdinary.length k
  have hw := (IntervalTriangle.widths k).2.2
  have hs : C.eval k + (d+1)*n*w*adder w + P.eval k ≤ budget C P := by
    rw [Polynomial.eval_add,query_eval,IntervalCover.Circuit.Gates.Decode.queryCost,add_assoc]
    refine Nat.add_le_add_left (le_trans ?_ (Nat.le_succ _)) _
    unfold adder
    gcongr
  exact TableMoment.grow (NativeCoupled.compose (add k U) ht hg) hs

theorem bias {G : pair → ProbComp Bool} {y : ℕ} (hg : Mixture V G y)
    {δ : ℝ} (hc : price y δ) : |score source G - score ($ᵗ pair) G| ≤ δ := by
  have h := BlockLWE.labeled χ (fun _ ↦ ()) (fun _ ↦ G ∘ firstCols (length k)) (y := y)
    (fun _ ↦ by
      rw [← zero_add y]
      exact NativeCoupled.compose _ (PackedOrdinary.wires (length k)) hg) hc
  simp only [PackedOrdinary.ordinary,PackedOrdinary.fair,Fintype.card_unit,
    Nat.cast_one,one_mul] at h
  rw [BlockLWE.average,← Finset.expect_const (ι := Ks) Finset.univ_nonempty
    (score ($ᵗ pair) G),← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans h

theorem finite {U : Tr → Tr} {G : Test} (C P : Polynomial ℕ)
    (hu : Builds W (pull U W) (C.eval k)) (hg : Mixture W G (P.eval k))
    {δ : ℝ} (hc : price (budget C P) δ) :
    UniversalShuffle.diff k (law k U) unif G ≤ δ := by
  rw [UniversalShuffle.diff,real,← uniform k U]
  exact bias k (compile k C P hu hg) hc

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseBatch
