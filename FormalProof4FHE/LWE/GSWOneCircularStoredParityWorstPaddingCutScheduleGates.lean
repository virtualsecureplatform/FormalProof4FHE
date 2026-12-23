import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSchedule

/-! # Gate bounds for data-dependent binary labels -/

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

def scheduleReady (L : Schedule k) (a : ℕ) :=
  ∀ j, Builds (systemWires k) {fun X ↦ L X j} a

noncomputable def scheduleCost (P : Polynomial ℕ) :=
  let d : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := d+d
  size*size*(l*(P+0+1)+l*(4*l+2))

theorem schedule_gates (hk : 1 ≤ k) (L : Schedule k) (P : Polynomial ℕ)
    (hl : scheduleReady k L (P.eval k)) :
    Builds (systemWires k) (pull (shiftRows k L) (systemWires k)) ((scheduleCost P).eval k) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hb (j : Edge k) :
      Has (systemWires k) ww (fun X ↦ (shiftRows k L X j).2)
        (ww * (P.eval k + 0 + 1) + adder ww) := by
    have hs := IntervalCover.Circuit.Gates.Validation.select («w» := ww) (hl j) (constant (-halfDigit k))
    simpa only [shiftRows,sub_eq_add_neg,show ∀ z : Bool, -(if z then halfDigit k else 0) = (if z then -halfDigit k else 0) from by intro z; cases z <;> simp,zero_add] using!
      plus hq (system_body k j) hs
  let e := (Fintype.equivFin (Edge k)).symm
  have hg := gather _ (fun i ↦ hb (e i))
  have hu (G : Edge k → Signals (System k)) : (⋃ i, G (e i)) = ⋃ j, G j := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨j,h⟩ ↦ ⟨e.symm j,by simpa using h⟩⟩
  rw [hu (fun j ↦ Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires
    ww (fun X ↦ (shiftRows k L X j).2))] at hg
  have hm : Builds (systemWires k)
      (⋃ (p : Edge k) (i : Fin N), Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires
        ww (fun X : System k ↦ (X p).1 i)) 0 := .wires Set.subset_union_left
  have ht := hm.parallel hg
  rw [zero_add] at ht
  refine Builds.budget ?_ (show E₀ * (ww * (P.eval k + 0 + 1) + adder ww) ≤ _ from ?_)
  · simpa only [systemWires,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
      pull,Set.image_union,Set.image_iUnion,← Set.range_comp,Function.comp_def,shiftRows] using! ht
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [scheduleCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,adder,
    Disclosure.Selective.Counts.high_width k hk]
  exact Nat.mul_le_mul_right _ he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
