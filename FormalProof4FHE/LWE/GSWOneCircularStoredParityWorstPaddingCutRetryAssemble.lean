import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRetryIterate

/-! # Assembling product rows into a single circuit -/

open OracleComp Matrix Filter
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
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

private theorem collectRows {α : Type} {S : Signals α} {a : ℕ} (U : Edge k → Signals α)
    (h : ∀ j, Builds S (U j) a) :
    Builds S (⋃ j, U j) (E₀*a) := by
  let e := (Fintype.equivFin (Edge k)).symm
  have hu : (⋃ i, U (e i)) = ⋃ j, U j := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨j,h⟩ ↦ ⟨e.symm j,by simpa using h⟩⟩
  rw [← hu]
  exact gather _ (fun i ↦ h (e i))



theorem assemble (F : Batch l → System k) {a : ℕ}
    (hf : ∀ j, live k l j → Fast k (fun X ↦ F X j) a) :
    computes k F (E₀*(N*(ww*a))+E₀*(ww*a)) := by
  have ht (j : Edge k) : Fast k (fun X ↦ trimRows k l (F X) j) a := by
    by_cases hj : live k l j
    · simpa only [trimRows,ite_eq_left hj] using hf j hj
    simpa only [trimRows,ite_eq_right hj] using zero_fast k (l := l) a
  unfold computes
  simp only [pull,systemWires,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    Set.image_union,Set.image_iUnion,← Set.range_comp,Function.comp_def]
  apply Builds.parallel
  · apply collectRows
    intro j
    apply gather
    intro i
    simpa only [Fintype.card_fin] using! bank _ (ht j (fun y ↦ y.1 i) (.inr ⟨i,rfl⟩))
  apply collectRows
  intro j
  simpa only [Fintype.card_fin] using! bank _ (ht j Prod.snd (.inl rfl))

end Mini.Remix.Roll

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
