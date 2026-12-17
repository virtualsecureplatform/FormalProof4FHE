import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDecoupleFamily

/-! # Native Boolean compilation for the independent block of cut errors -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "ww" => (w+w)
local notation "bitsOf" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires

private theorem gatherRows {I : Type} [Fintype I] {X : Type} {Sig : Signals X} {b : ℕ} (U : I → Signals X)
    (h : ∀ i, Builds Sig (U i) b) : Builds Sig (⋃ i, U i) (Fintype.card I*b) := by
  have aux (rows : Finset (I)) : Builds Sig (⋃ i ∈ rows, U i) (rows.card*b) := by
    induction rows using Finset.induction_on with
    | empty => simp only [Finset.card_empty,zero_mul,Finset.notMem_empty,Set.iUnion_of_empty,
        Set.iUnion_empty]; exact .wires (Set.empty_subset _)
    | @insert i rows hin ih =>
      rw [Finset.card_insert_of_notMem hin,Nat.succ_mul,add_comm,Finset.set_biUnion_insert]
      exact .parallel (h i) ih
  simpa using aux Finset.univ


def injectCut (v : Edge k → Bool) (X : System k) : System k :=
  fun j ↦ ((X j).1 - incident k j,(X j).2 - (if v j then halfDigit k else 0))

noncomputable def injectCost : Polynomial ℕ :=
  let d : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := d+d
  size*size*(size+1)*(l*(4*l+2))

theorem inject_cut_gates (hk : 1 ≤ k) (v : Edge k → Bool) :
    Builds (systemWires k) (pull (injectCut k v) (systemWires k)) (injectCost.eval k) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hm (j : Edge k) (i : Fin N) :
      Has (systemWires k) ww (fun X ↦ (injectCut k v X j).1 i) (adder ww) := by
    simp only [injectCut,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]
    simpa using plus hq (system_mask k j i) (constant (-incident k j i))
  have hb (j : Edge k) :
      Has (systemWires k) ww (fun X ↦ (injectCut k v X j).2) (adder ww) := by
    simp only [injectCut,sub_eq_add_neg]
    simpa using plus hq (system_body k j) (constant (-(if v j then halfDigit k else 0)))
  have hg := (gatherRows _ (fun j ↦ gatherRows _ (hm j))).parallel (gatherRows _ hb)
  refine Builds.budget ?_ (show E₀ * (Fintype.card (Fin N) * adder ww) + E₀ * adder ww ≤ _ from ?_)
  · simpa only [systemWires,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,pull,Set.image_union,Set.image_iUnion,← Set.range_comp,
      Function.comp_def] using! hg
  have hl : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [Fintype.card_fin,injectCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,adder,Disclosure.Selective.Counts.high_width k hk]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))
  exact le_of_eq (by unfold scale; ring)

def withCut (hk : 3 ≤ k) (r : Slots k) (v : Edge k → Bool) (F : System k → Bool) :=
  F ∘ injectCut k v ∘ unlabelled k hk r

theorem with_cut_gates (hk : 3 ≤ k) (r : Slots k) (v : Edge k → Bool)
    (F : System k → Bool) (J : Polynomial ℕ) (hf : Builds (systemWires k) {F} (J.eval k)) :
    Builds raw {withCut k hk r v F} ((injectCost+J).eval k) := by
  have h := (inject_cut_gates k (by omega) v).series (hf.subst (injectCut k v))
  have ht := (unlabelled_gates k hk r).series (h.subst (unlabelled k hk r))
  simpa only [Polynomial.eval_add,zero_add,pull,Set.image_singleton,withCut,Function.comp_def]
    using! ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
