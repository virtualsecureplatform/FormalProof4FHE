import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftRestriction
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSecond

/-! # Fixed translations of selected equations at native noise -/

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

def addRows (d X : System k) : System k :=
  fun j ↦ ((X j).1 + (d j).1,(X j).2 + (d j).2)

theorem add_rows_injective (d : System k) : Function.Injective (addRows k d) := by
  intro X Y₁ h
  funext j
  simpa only [addRows,Prod.mk.injEq,add_left_inj,← Prod.ext_iff] using congrFun h j

private theorem allRows {a : ℕ} (U : Edge k → Signals (System k))
    (h : ∀ j, Builds (systemWires k) (U j) a) :
    Builds (systemWires k) (⋃ j, U j) (E₀*a) := by
  let e := (Fintype.equivFin (Edge k)).symm
  have hu : (⋃ i, U (e i)) = ⋃ j, U j := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨j,h⟩ ↦ ⟨e.symm j,by simpa using h⟩⟩
  rw [← hu]
  exact gather _ (fun i ↦ h (e i))

theorem add_rows_gates (hk : 1 ≤ k) (d : System k) :
    Builds (systemWires k) (pull (addRows k d) (systemWires k)) (injectCost.eval k) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hm (j : Edge k) (i : Fin N) :
      Has (systemWires k) ww (fun X ↦ (addRows k d X j).1 i) (adder ww) := by
    simpa only [zero_add,addRows,Pi.add_apply] using!
      plus hq (system_mask k j i) (constant ((d j).1 i))
  have hb (j : Edge k) :
      Has (systemWires k) ww (fun X ↦ (addRows k d X j).2) (adder ww) := by
    simpa only [zero_add,addRows] using! plus hq (system_body k j) (constant ((d j).2))
  have hg := (allRows k _ (fun j ↦ gather _ (hm j))).parallel (allRows k _ hb)
  refine Builds.budget ?_ (show E₀ * (N * adder ww) + E₀ * adder ww ≤ _ from ?_)
  · simpa only [systemWires,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,pull,Set.image_union,Set.image_iUnion,← Set.range_comp,
      Function.comp_def] using! hg
  have hl : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [injectCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,adder,Disclosure.Selective.Counts.high_width k hk]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))
  exact le_of_eq (by unfold scale; ring)


theorem add_base (hk : 3 ≤ k) (r : Slots k) (X z : Batch k) :
    baseRows k hk r (X + z) = addRows k (unlabelled k hk r z) (baseRows k hk r X) := by
  have ht : unlabelled k hk r (X + z) = addRows k (unlabelled k hk r z) (unlabelled k hk r X) := map_add (selectedSystem k hk r) X z
  funext j
  simp only [baseRows,Function.comp_apply,ht,addRows,injectCut,
    Bool.false_eq_true,ite_false,sub_zero,add_sub_right_comm]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
