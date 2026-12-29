import FormalProof4FHE.LWE.GSWOneCircularOmitChallengeSecurity

/-! # Full security and one ordinary LWE challenge with quadratic hints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrdinaryChallenge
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

open FirstSample (sample)
open FirstMask (Moves)
open Tangent.Clique.Direct.Square (mix_score)
open IntervalCover.Circuit.Gates.Decode (budget)

open FixedBlock (fixed)

open ResponsePad (afterHints distance blind)
open FixedBlock (allowance Blocks)

/-! ## Restoring a fixed block while preserving each signed response test -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "Block" => Finset (Fin d)
local notation "price" => FirstMask.price d n (width k)
local notation "source" => PackedTriangle.source
local notation "Col" => Fin n

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

theorem signed (U : Block) (hc : ∀ i, ∃ C, Moves i Z C) (F : Test) :
    ∃ G : Test, (∀ a, Mixture S F a → Mixture S G (U.card * price + a)) ∧
      ∀ z : Ys, score (fixed χ Z U) (fun X ↦ G (X+(0,z))) =
        score (source χ Z) (fun X ↦ F (X+(0,z))) := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨F,fun _ h ↦ by simpa,fun z ↦ by rw [FixedBlock.empty]⟩
  | @insert i U hi ih =>
    obtain ⟨G,hg,hz⟩ := ih
    obtain ⟨C,hm⟩ := hc i
    refine ⟨FirstSample.view i C G,?_,?_⟩
    · intro a hf
      rw [Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm (_ * price),add_assoc]
      exact FixedBlock.cost i C (hg a hf)
    intro z
    rw [FirstSample.commutes,FixedBlock.step χ hi hm,hz]

theorem pad {U : Block} {F G : Test}
    (hz : ∀ z : Ys, score (fixed χ Z U) (fun X ↦ G (X+(0,z))) =
      score (source χ Z) (fun X ↦ F (X+(0,z)))) (h : R) (c : Col) :
    distance (source χ Z) h c F = distance (fixed χ Z U) h c G := by
  have h₀ : score (fixed χ Z U) G = score (source χ Z) F := by
    simpa only [show ((0,0) : Tr) = 0 from rfl,add_zero] using hz 0
  rw [distance,distance,h₀,blind,blind,mix_score,mix_score]
  congr 2
  exact Finset.expect_congr rfl fun z _ ↦ (hz (Pi.single c (h*z))).symm

end

/-! ## Exact sample comparison for a compiled stored observer -/

section
variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "offer" => ViewObserver k
local notation "Z" => IntervalOrdinary.correction k
local notation "χ" => narrow (FreeSet.index k)
local notation "src" => IntervalTriangle.source k
variable (U : Finset (Fin (aux k)))
variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "reader" F:arg => OmitChallenge.compiled k e F

noncomputable def sampler (F : Test) : Test :=
  Classical.choose (signed χ Z U (fun i ↦ FirstMask.translation i b) F)

noncomputable def compiled (F : offer) : Test := sampler k U (reader F)

theorem efficient (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (StoredParity.Circuit.wires k) F (P.eval k)) :
    Mixture (signals k) (compiled k U e F) ((allowance (NativeTriangle.budget P)).eval k) := by
  have h := (Classical.choose_spec (signed χ Z U (fun i ↦ FirstMask.translation i b)
    (reader F))).1
  exact budget (h _ (OmitChallenge.efficient k e P F hf))
    (FixedBlock.available k U (NativeTriangle.budget P))

theorem exact_test (F : offer) (c : ix) (hc : c ∈ FixedBlock.ordinary U) :
    distance src 1 c (reader F) =
      |Sketch.accept (afterHints c χ Z U true (compiled k U e F)) -
        Sketch.accept (afterHints c χ Z U false (compiled k U e F))| := by
  have h := (Classical.choose_spec (signed χ Z U (fun i ↦ FirstMask.translation i b)
    (reader F))).2
  rw [← ResponsePad.challenge c χ Z U (fun s ↦ FixedBlock.clean k U s c hc)]
  exact pad χ Z h 1 c

end

/-! ## One ordinary sample against uniform after all other hints -/

section
local notation "χ" i:arg => narrow (index i)
local notation "Z" i:arg => IntervalOrdinary.correction i
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "regular" => OuterLWE.Secure index aux
local notation "Emb" i:arg => Fin (aux i) ⊕ Fin (dimension i-aux i) ≃ Fin (dimension i)

def Covers (U : Blocks) := ∀ᶠ i in atTop, ∀ c : Cols i, c.val = 0 →
  c ∈ FixedBlock.ordinary (U i)

def Game (U : Blocks) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ F : ViewObserver i,
      Mixture (StoredParity.Circuit.wires i) F (P.eval i) →
        ∀ (e : Emb i) (c : Cols i), c.val = 0 →
          |Sketch.accept (afterHints c (χ i) (Z i) (U i) true (compiled i (U i) e F)) -
            Sketch.accept (afterHints c (χ i) (Z i) (U i) false (compiled i (U i) e F))| ≤ δ i

theorem one_iff (U : Blocks) (hu : Covers U) : OmitChallenge.One ↔ Game U := by
  constructor
  · intro h P
    obtain ⟨δ,hd,ht⟩ := h P
    refine ⟨δ,hd,?_⟩
    filter_upwards [hu,ht] with i hi hv
    refine ⟨hv.1,fun F hf e c hc ↦ ?_⟩
    rw [← exact_test i (U i) e F c (hi c hc)]
    exact hv.2 F hf e c hc
  intro h P
  obtain ⟨δ,hd,ht⟩ := h P
  refine ⟨δ,hd,?_⟩
  filter_upwards [hu,ht] with i hi hv
  refine ⟨hv.1,fun F hf e c hc ↦ ?_⟩
  rw [exact_test i (U i) e F c (hi c hc)]
  exact hv.2 F hf e c hc

theorem full_iff (hl : regular) (U : Blocks) (hu : Covers U) : Full ↔ Game U :=
  (OmitChallenge.full_iff hl).trans (one_iff U hu)

theorem logarithmic (hl : regular) : Full ↔ Game FixedBlock.logBlock :=
  full_iff hl _ ResponsePad.ordinary_first

theorem sparse (hl : regular) : Full ↔ Game FixedBlock.front :=
  full_iff hl _ FixedBlock.delayed_first

theorem all (U : Blocks) (h : ResponsePad.Fresh U) : Game U := by
  intro P
  obtain ⟨δ,hd,ht⟩ := h (allowance (NativeTriangle.budget P))
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht] with i hi
  exact ⟨hi.1,fun F hf e c hc ↦ hi.2 c hc _ (efficient i (U i) e P F hf)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OrdinaryChallenge
