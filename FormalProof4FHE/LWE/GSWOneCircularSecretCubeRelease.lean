import FormalProof4FHE.LWE.GSWOneCircularSecretCubeControl

/-! # Recovering every control with one bit per group -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretCube
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section

variable (k : ℕ) {u l : ℕ}
local notation "Obs" => HelperEntropy.Observation k
local notation "Body" => Correction.Affine.Body k
local notation "Tickets" => Bits u

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin l × Bool ↪ Fin (dimension k))
local notation "Piece" => Fin l → Correction.Affine.Body k

noncomputable def outsideRows (X : Obs) : Obs :=
  (fun i j ↦ if Control k j ∧ i ∈ Set.range L then 0 else X.1 i j,X.2)

noncomputable def piece (X : Obs) (a : Fin u) (b : Bool) : Piece :=
  fun j ↦ RowSwap.row k X (L (a,j,b))

noncomputable def number (V : Piece) := ((Fintype.equivFin (Fin l → Correction.Affine.Body k)) V).val

theorem number_injective : Function.Injective (number (l := l) k) :=
  fun _ _ h ↦ (Fintype.equivFin (Fin l → Correction.Affine.Body k)).injective (Fin.ext h)

noncomputable def index (X : Obs) (a : Fin u) (b : Bool) := number k (piece k L X a b)

noncomputable def release (X : Obs) :=
  (outsideRows k L X,fun a ↦ WordSwap.values (index k L X a false) (index k L X a true))

noncomputable def tags (X : Obs) : Tickets :=
  fun a ↦ decide (index k L X a false < index k L X a true)

theorem outside_act (X : Obs) (x : Tickets) :
    outsideRows k L (act k L x X) = outsideRows k L X := by
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) rfl
  by_cases hj : Control k j
  · by_cases hi : i ∈ Set.range L
    · simp only [outsideRows,ite_eq_left (And.intro hj hi)]
    simp [outsideRows,act,hj,move_out L x i hi]
  simp [outsideRows,act,hj]

theorem piece_act (X : Obs) (x : Tickets) (a : Fin u) (b : Bool) :
    piece k L (act k L x X) a b = piece k L X a (b ^^ x a) := by
  funext j c
  by_cases hh : Control k c <;> simp [piece,RowSwap.row,act,hh,move_at]

theorem release_act (X : Obs) (x : Tickets) :
    release k L (act k L x X) = release k L X := by
  refine Prod.ext (outside_act k L X x) ?_
  funext a
  simp only [release,index,piece_act]
  cases x a <;> simp only [Bool.xor_false,Bool.false_xor,Bool.true_xor,Bool.not_true]
  exact WordSwap.flip _ _

theorem complete (X Y : Obs) (hr : release k L X = release k L Y)
    (ht : tags k L X = tags k L Y) : X = Y := by
  obtain ⟨he,hv⟩ := Prod.mk.inj hr
  have hb := congrArg Prod.snd he
  refine Prod.ext ?_ hb
  apply Matrix.ext
  intro i j
  by_cases h : Control k j ∧ i ∈ Set.range L
  · obtain ⟨hj,⟨⟨a,c,b⟩,rfl⟩⟩ := h
    have ha := WordSwap.ordered_values (congrFun hv a) (congrFun ht a)
    have hw : piece k L X a b = piece k L Y a b := by
      apply number_injective
      cases b
      · exact ha.1
      exact ha.2
    simpa only [piece,RowSwap.row,ite_eq_left hj] using congrFun (congrFun hw c) j
  simpa only [outsideRows,ite_eq_right h] using congrArg (fun Z ↦ Z.1 i j) he

end

end FormalProof4FHE.LWE.GSWOneCircular.SecretCube
