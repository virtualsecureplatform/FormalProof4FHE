import FormalProof4FHE.LWE.GSWOneCircularOuterLWEExpansion

/-! # Projection for a translated observation at the original parameter -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OuterLWE
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeSpread (SmallCost)
open FreeSet (aux)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeLift (work)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeResize (widen)
open NativeShort (project)
open IntervalCover (noise radiusAt)
open FormalProof4FHE.BlockBinary
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open BinaryAux (code Image projected)

/-! ## Projected observations of the interval sampler -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "V" j:arg => modulus j
local notation "Ks" => Bits (dimension k)
local notation "Q" => modulus k
local notation "U" j:arg => padding k j
local notation "Obs" => HelperEntropy.Observation k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k

local notation "offer" => ViewObserver k
local notation "pick" j:arg => BatchTranscript (ZMod (padding k j)) (dimension k) (count k)
local notation "X" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Bit" f:arg => fun x ↦ (pure (f x) : ProbComp Bool)

open NativePublic (run)

variable (χ : ProbComp (ZMod (modulus k)))

noncomputable def value (F : offer) (s : Ks) (z : Obs) :=
  run χ s z (liftObserver (native k) N pub F)

theorem eval (F : offer) (s : Ks) (z : Obs) :
    value k χ F s z =
      𝔼 A, expectation (ProbComp.sampleIID M χ) fun e ↦
        PairBalance.test k F ((A,binaryEmbed s ᵥ* A + e) + z) := by
  simp only [value,run,score,Tangent.Twin.fixed,liftObserver,PairBalance.test,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

/-- Each realization of the projected experiment retains only overlap
counts with a matrix of d binary rows. The matrix itself can be random. -/
def Factors (d : ℕ) (μ : ProbComp (X)) :=
  ∀ Y ∈ support μ, ∃ (C : Fin d → Ks) (b : Image k d → Obs), ∀ s, Y s = b (code C s)

noncomputable def predicted (μ : ProbComp (X)) (F : offer) (s : Ks) (z : Obs) :=
  expectation μ (fun Y ↦ PairBalance.test k F (Y s + z))

def Close (F : offer) (d : ℕ) (ε : ℝ) :=
  ∃ μ : ProbComp (X), Factors k d μ ∧
    ∀ s z, |value k χ F s z - predicted k μ F s z| ≤ ε

def draw (j d : ℕ) : ProbComp (X) := do
  let L ← $ᵗ (pick j)
  let f ← ProbComp.sampleIID M χ
  let E ← ProbComp.sampleIID N (ProbComp.sampleIID M (narrow j))
  let C ← $ᵗ (Fin d → Bits N)
  let H ← $ᵗ Matrix (Fin d) (Fin M) (ZMod (V j))
  let e ← ProbComp.sampleIID M (narrow j)
  return fun s ↦ widen Q L (NativeSpread.matrix C E H,project s C ᵥ* H + e) f

theorem factors (j d : ℕ) : Factors k d (draw k χ j d) := by
  intro Y hY
  simp only [draw,support_bind,Set.mem_iUnion,support_pure,Set.mem_singleton_iff] at hY
  obtain ⟨L,_,f,_,E,_,C,_,H,_,e,_,rfl⟩ := hY
  refine ⟨C,fun a ↦ widen Q L
    (NativeSpread.matrix C E H,(fun i ↦ ((a i).val : ZMod (V j))) ᵥ* H + e) f,fun s ↦ ?_⟩
  simp only [BinaryAux.project_code]

theorem read (j d : ℕ) (s : Ks) (z : Obs) (f : O → Bool) :
    predicted k (draw k χ j d) (Bit f) s z =
      projected (U j) d (narrow j) χ (NativeHints.read k f z) s := by
  simp only [predicted,PairBalance.test,Amplify.pure_flag,draw,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,projected,NativeSpread.usingKey,
    NativeSpread.actual,NativeSpread.fixed]
  rfl

theorem fixed (s : Ks) (z : Obs) (f : O → Bool) :
    value k χ (Bit f) s z = NativeSpread.fixed χ (NativeHints.read k f z) (binaryEmbed s) := by
  simp only [eval,PairBalance.test,Amplify.pure_flag]
  rfl

end

/-! ## Joint projection for every translation of a stored interval test -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "V" j:arg => modulus j
local notation "Q" => modulus k
local notation "U" j:arg => padding k j
local notation "O" => StoredParity.Circuit.View k
local notation "S" => StoredParity.Circuit.wires k
local notation "R" => radiusAt k
local notation "t" => retries k

local notation "J" => FreeSet.index k
local notation "D" => aux k
local notation "w" => width (FreeSet.index k)
local notation "Bit" f:arg => fun x ↦ (pure (f x) : ProbComp Bool)

open NativePublic (run)

local notation "χ" => noise k
local notation "η" => narrow (FreeSet.index k)
local notation "A" P:arg => Polynomial.eval k (queryPoly P)
local notation "Budget" P:arg => Polynomial.eval k (HelperEntropy.work (queryPoly P))

theorem finite (P : Polynomial ℕ) {δ : ℝ} (hd : SmallCost (V J) D M w (Budget P) η δ)
    (f : O → Bool) (hf : Builds S {f} (P.eval k)) :
    Close k χ (Bit f) D (residual k δ) := by
  refine ⟨_,factors k χ J D,fun s z ↦ ?_⟩
  rw [fixed,read]
  have hw : W-w+w = W := Nat.sub_add_cancel
    (Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) 2)
  have hg : Builds (batch Q N M (W-w+w)) {NativeHints.read k f z} (A P) := by
    rw [hw]
    exact NativeHints.read_gates k P f hf z
  have hs : SmallCost (V J) D M w (work N D M w (W-w+w) (A P)) η δ := by
    rw [hw]
    exact fun _ h ↦ hd _ (h.budget (cost_bound k (queryPoly P) (FreeSet.below_outer k) (fits k)))
  exact BinaryAux.compare (show U J = 2^(W-w) from rfl) (show V J = 2^w by unfold modulus; rfl)
    (split k (FreeSet.below_outer k)) hg D R t (narrowPrecision J) η (narrow_support_bound J) hs s

theorem family (hl : Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, ∀ f : StoredParity.Circuit.View i → Bool,
        Builds (StoredParity.Circuit.wires i) {f} (P.eval i) →
        Close i (noise i) (fun y ↦ pure (f y)) (aux i) (ε i) := by
  obtain ⟨δ,_,hδ,h⟩ := uniform_cost _ _ hl (HelperEntropy.work (queryPoly P))
  exact ⟨_,residual_small hδ,fun i ↦ finite i P (h i)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OuterLWE
