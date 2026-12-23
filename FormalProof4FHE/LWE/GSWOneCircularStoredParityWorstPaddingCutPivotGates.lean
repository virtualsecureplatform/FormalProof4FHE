import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotLaw

/-! # Circuit cost of the reversible single-coordinate transformation -/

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
local notation "wireSet" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires

noncomputable def pivotCost (P : Polynomial ℕ) :=
  let d : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := d+d
  size*size*(size*(l*(P+0+1)+l*(4*l+2)+l*(4*l+2))) + scheduleCost P

theorem pivot_gates (hk : 1 ≤ k) (p : Pivot k) (L : Schedule k) (P : Polynomial ℕ)
    (hl : scheduleReady k L (P.eval k)) :
    Builds (systemWires k) (pull (pivotRows k p L) (systemWires k)) ((pivotCost P).eval k) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  let a := ww*(P.eval k + 0+1)+adder ww+adder ww
  have hm (j : Edge k) (i : Fin N) :
      Has (systemWires k) ww (fun X ↦ (pivotRows k p L X j).1 i) a := by
    let u := stepMask k (p j) false i
    let v := stepMask k (p j) true i
    have hs := IntervalCover.Circuit.Gates.Validation.select («w» := ww) (hl j)
      (constant (v-u))
    have ht := plus hq (system_mask k j i) (plus hq hs (constant u))
    have he (X : System k) : (pivotRows k p L X j).1 i =
        (X j).1 i + ((if L X j then v-u else 0) + u) := by
      simp only [pivotRows,Pi.add_apply]
      cases L X j <;> simp [u,v]
    simpa only [he,a,zero_add,add_zero] using! ht
  let e := (Fintype.equivFin (Edge k)).symm
  have hg := gather _ (fun i ↦ gather _ (hm (e i)))
  have hu (G : Edge k → Signals (System k)) : (⋃ i, G (e i)) = ⋃ j, G j := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨j,h⟩ ↦ ⟨e.symm j,by simpa using h⟩⟩
  rw [hu (fun j ↦ ⋃ i, wireSet ww (fun X ↦ (pivotRows k p L X j).1 i))] at hg
  have ht := hg.parallel (schedule_gates k hk L P hl)
  refine (ht.series (n := 0) (.wires ?_)).budget ?_
  · rintro _ ⟨_,h,rfl⟩
    rcases h with h|h
    · obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨i,rfl'⟩ := Set.mem_iUnion.mp h
      obtain ⟨z,rfl⟩ := rfl'
      exact Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,z,rfl⟩⟩)
    obtain ⟨j,z,rfl⟩ := Set.mem_iUnion.mp h
    exact Or.inr ⟨_,Or.inr (Set.mem_iUnion.mpr ⟨j,z,rfl⟩),rfl⟩
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [pivotCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,a,adder,
    Disclosure.Selective.Counts.high_width k hk,add_zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
