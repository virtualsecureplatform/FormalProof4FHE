import FormalProof4FHE.LWE.GSWOneCircularMaskResponseSecurity

/-! # Small mask circuits for weighted Walsh expansions -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskComparison
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open NativeHints (address internal)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product at_level product)
open NativeSketch (charge residual)
open LabelledBlock (phase translate)


open NativeHints (expose)
open CommonPhase (Signed Term)


open MaskResponse (Factors expanded Factored)

/-! ## Computing Walsh signs of Boolean outputs -/

section

variable {X : Type} {n r : ℕ} {S : Signals X}
local notation "wSign" a:arg b:arg => (Parity.walsh a b : ℝ)

theorem parity_gates (v : X → Bits n) (hv : ∀ i, Builds S {fun x ↦ v x i} r)
    (a : Bits n) (J : Finset (Fin n)) :
    ∃ f : X → Bool, Builds S {f} (J.card * (r+1)) ∧
      ∀ x, Parity.bitSign (f x) = ∏ i ∈ J, Parity.bitSign (a i && v x i) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ false,?_,?_⟩
    · rw [Finset.card_empty,zero_mul]
      exact .constant _ _
    simp [Parity.bitSign]
  | @insert i J hi ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨fun x ↦ f x ^^ (a i && v x i),?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,Nat.succ_mul,← Nat.add_assoc]
      exact combine hf (hv i) (fun b c ↦ b ^^ (a i && c))
    intro x
    rw [Finset.prod_insert hi,← he]
    dsimp only
    cases f x <;> cases a i <;> cases v x i <;> rfl

theorem gates (v : X → Bits n) (hv : ∀ i, Builds S {fun x ↦ v x i} r)
    (a : Bits n) :
    ∃ f : X → Bool, Builds S {f} (n * (r+1)) ∧
      ∀ x, wSign a (v x) = 1 - 2 * Sketch.accept (pure (f x)) := by
  obtain ⟨f,hf,he⟩ := parity_gates v hv a Finset.univ
  refine ⟨f,by simpa using hf,?_⟩
  intro x
  rw [Parity.walsh,← he]
  cases f x <;> norm_num [Parity.bitSign,Sketch.accept]

theorem indicator (u v : Bits n) :
    (if u = v then (1:ℝ) else 0) =
      ∑ a, (wSign a u / Fintype.card (Bits n)) * wSign a v := by
  simp only [div_mul_eq_mul_div,← Finset.sum_div,SearchFiber.orthogonal]
  split <;> simp

end

/-! ## A weighted sum of Walsh expansions on exposed mask features -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "SetK" => Finset (Fin (dimension k))
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k

variable (D : ViewObserver k)

variable {n : ℕ}
local notation "wSign" a:arg b:arg => (Parity.walsh a b : ℝ)
variable {I : Type} [Fintype I]
local notation "fv" => I → Y → ViewK → Bits n
local notation "wt" => I → Y → Bits n → ℝ
local notation "seen" H:arg i:arg y:arg => expose k (H i) y
local notation "readMask" v:arg H:arg i:arg y:arg A:arg =>
  v i (expose k (H i) y) (save (A,0))

theorem factors {d r p : ℕ} {B : ℝ} (H : I → SetK) (v : fv) (a w : wt)
    (hd : ∀ i, d ≤ (H i).card) (hp : n*(r+1) ≤ p)
    (hg : ∀ i b j, Builds wire {fun X ↦ v i b X j} r)
    (hw : ∀ i y t, |w i y t| ≤ a i (seen H i y) t)
    (hb : (𝔼 y, ∑ i, ∑ t, a i (seen H i y) t) ≤ B)
    (he : ∀ y, ∃ c : ℝ, ∀ A, response k D A y = c +
      ∑ i, ∑ t, w i y t * wSign t (readMask v H i y A)) :
    Factors k D d p (2*B) := by
  choose f hf hf' using fun i b t ↦ gates (v i b) (hg i b) t
  let g (j : I × Bits n) (b : Y) : O := fun X ↦ pure (f j.1 b j.2 X)
  have hs (i : I) (b : Y) (t : Bits n) (A : Mask) :
      wSign t (v i b (save (A,0))) = 1 - 2 * response k (g (i,t) b) A 0 :=
    hf' i b t (save (A,0))
  refine expanded k D (fun j : I × Bits n ↦ H j.1)
    (fun j b ↦ 2 * a j.1 b j.2) (fun j y ↦ -2 * w j.1 y j.2)
    g (fun _ _ ↦ 0) (fun j ↦ hd j.1) ?_ ?_ ?_ ?_
  · exact fun j b ↦ NativeAdaptive.deterministic k _ ((hf j.1 b j.2).budget hp)
  · rintro ⟨i,t⟩ y
    dsimp only
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hw i y t) (by norm_num)
  · simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  intro y
  obtain ⟨c,hc⟩ := he y
  refine ⟨c + ∑ i, ∑ t, w i y t,fun A ↦ ?_⟩
  rw [hc,Fintype.sum_prod_type,add_assoc]
  simp only [← Finset.sum_add_distrib,hs]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskComparison
