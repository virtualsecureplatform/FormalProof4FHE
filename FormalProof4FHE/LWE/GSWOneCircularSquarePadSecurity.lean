import FormalProof4FHE.LWE.GSWOneCircularSquarePadLaws

/-! # Privacy of the secret-dependent hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SquarePad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OneSquare (linear coefficient)

/-! ## Reader conversions for the exact hint comparison -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)

def unmask (F : OneSquare.Input k → ProbComp Bool) (X : Input k) :=
  F (decode k X.1 X.2)

def mixHint (F : Input k → ProbComp Bool) (X : OneSquare.Input k) : ProbComp Bool := do
  let h ← $ᵗ G
  atHint k F h X

noncomputable def gap (F : Input k → ProbComp Bool) :=
  |score (linked k) F - score (separate k) F|

noncomputable def diff (F : OneSquare.Input k → ProbComp Bool) :=
  |score (OneSquare.sample k) F - score ($ᵗ (OneSquare.Input k)) F|

theorem mix_score (P : ProbComp (OneSquare.Input k)) (F : Input k → ProbComp Bool) :
    score P (mixHint k F) = 𝔼 h, score P (atHint k F h) := by
  unfold score mixHint
  rw [probOutput_bind_bind_swap,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem mix_gap (F : Input k → ProbComp Bool) : gap k F = diff k (mixHint k F) := by
  rw [gap,diff,mix_score,mix_score,linked_score,separate_score]

theorem decode_gap (F : OneSquare.Input k → ProbComp Bool) :
    gap k (unmask k F) = diff k F := by
  have he (h : G) : atHint k (unmask k F) h = F := by
    funext X
    change F ((translation k h).symm (translation k h X)) = F X
    rw [Equiv.symm_apply_apply]
  rw [gap,linked_score,separate_score]
  simp only [he,Fintype.expect_const,diff]

theorem bridge (F : OneSquare.Input k → ProbComp Bool) :
    |diff k F - OneSquare.change k F| ≤ OneSquare.bias k F := by
  unfold diff OneSquare.change OneSquare.bias
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

end

/-! ## Polynomial costs of the public translations -/

section
variable {q m j : ℕ}
local notation "C" => ZMod q
local notation "Y" => (Fin m → ZMod q) × ZMod q

theorem add_size (hq : q = 2^j) (z : Fin m → C) (u : C) :
    Builds (RadixDrift.inputs q m j)
      (pull (fun X : Y ↦ (X.1 + z,X.2 + u)) (RadixDrift.inputs q m j)) (RadixDrift.cost m j) := by
  let f : BatchTranscript C m 1 → BatchTranscript C m 1 := fun X ↦
    (Matrix.of fun i l ↦ X.1 i l + z i,fun l ↦ X.2 l + u)
  have hf : BatchSize (batch q m 1 j) j f (0+0+adder j) :=
    ⟨fun i l ↦ plus hq (input.mask i l) (constant (z i)),
      fun l ↦ plus hq (input.body l) (constant u)⟩
  have hh := (bundle hf).subst RadixDrift.row
  unfold RadixDrift.inputs pull
  rw [Set.image_image]
  unfold pull at hh
  rw [Set.image_image] at hh
  exact hh

noncomputable def expense : Polynomial ℕ :=
  let x := (Polynomial.X+1)^2 * (size*size)*2
  (size+1)*1*x*(0+0+x*(4*x+2))

end
section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)

theorem gates : RadixDrift.cost d (w*L*2) ≤ expense.eval k := by
  have hh : d ≤ dimension k := IntervalTriangle.room k
  have hw : w ≤ width k := (IntervalTriangle.widths k).2.2
  have h : expense.eval k =
      RadixDrift.cost (dimension k) (width k * (dimension k * dimension k)*2) := by
    simp only [expense,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_zero,size_eq]
    rfl
  rw [h]
  unfold RadixDrift.cost adder
  gcongr

theorem digits : Q^2 = 2^(w*L*2) := by rw [OneSquare.digits,← pow_mul]

theorem translate (h : G) : Builds (OneSquare.signals k)
    (pull (write k h) (OneSquare.signals k)) (expense.eval k) := by
  unfold write
  simp only [sub_eq_add_neg]
  exact (add_size (digits k) (-slope k h) (pad (coefficient k) h)).budget (gates k)

theorem undo (h : G) : Builds (OneSquare.signals k)
    (pull (decode k h) (OneSquare.signals k)) (expense.eval k) := by
  unfold decode
  simp only [sub_eq_add_neg]
  exact (add_size (digits k) (slope k h) (-pad (coefficient k) h)).budget (gates k)

end

/-! ## The masked linear disclosure criterion -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

abbrev Readers := ∀ i, Input i → ProbComp Bool

def Efficient (P : Polynomial ℕ) (F : Readers) :=
  ∀ i h, Mixture (OneSquare.signals i) (fun X ↦ F i (h,X)) (P.eval i)

def Near (F : Readers) := negligible (fun i ↦ ENNReal.ofReal (gap i (F i)))
def Private := ∀ P F, Efficient P F → Near F

theorem mix_size (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    OneSquare.Efficient (expense+P) (fun i ↦ mixHint i (F i)) := by
  intro i
  rw [Polynomial.eval_add]
  refine OrderRank.choose_size ($ᵗ ZMod (((modulus (FreeSet.index i))^(aux i * aux i))^2))
    (atHint i (F i)) (fun h ↦ ?_)
  exact NativeCoupled.compose (D := fun X ↦ F i (h,X)) (write i h) (translate i h) (hf i h)

theorem undo_size (P : Polynomial ℕ) (F : OneSquare.Readers) (hf : OneSquare.Efficient P F) :
    Efficient (expense+P) (fun i ↦ unmask i (F i)) := by
  intro i h
  rw [Polynomial.eval_add]
  exact NativeCoupled.compose _ (undo i h) (hf i)

theorem mix_iff (hl : regular) (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    Near F ↔ OneSquare.Near (fun i ↦ mixHint i (F i)) := by
  apply ActiveSet.negligible_iff (OneSquare.zero_private hl _ _ (mix_size P F hf))
  exact Eventually.of_forall fun i ↦ by rw [mix_gap]; exact bridge i _

theorem unmask_iff (hl : regular) (P : Polynomial ℕ) (F : OneSquare.Readers)
    (hf : OneSquare.Efficient P F) :
    Near (fun i ↦ unmask i (F i)) ↔ OneSquare.Near F := by
  apply ActiveSet.negligible_iff (OneSquare.zero_private hl P F hf)
  exact Eventually.of_forall fun i ↦ by rw [decode_gap]; exact bridge i _

theorem private_iff (hl : regular) : Private ↔ OneSquare.Private := by
  constructor
  · exact fun h P F hf ↦ (unmask_iff hl P F hf).mp (h _ _ (undo_size P F hf))
  exact fun h P F hf ↦ (mix_iff hl P F hf).mpr (h _ _ (mix_size P F hf))

def read (k : ℕ) (F : ViewObserver k) : Input k → ProbComp Bool :=
  unmask k (OneSquare.read k F)

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ read i (F i)) :=
  (OneSquare.compiled hl P F hf).trans
    (unmask_iff hl (NativeTriangle.budget P) _ fun i ↦
      OneSquare.get i (OneProduct.efficient i P _ (hf i))).symm

theorem full_iff (hl : regular) : Full ↔ ∀ P F, Small F P → Near (fun i ↦ read i (F i)) :=
  ⟨fun h P F hf ↦ (compiled hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) (hp : Private) : Operational.Reusable noise ∧ Full :=
  OneSquare.family hl ((private_iff hl).mp hp)

end

end FormalProof4FHE.LWE.GSWOneCircular.SquarePad
