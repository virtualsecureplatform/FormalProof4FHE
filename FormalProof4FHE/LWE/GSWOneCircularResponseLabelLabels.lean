import FormalProof4FHE.LWE.GSWOneCircularOrderLabelSecurity

/-! # Encoding both possible labels for a changed order -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseLabel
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

open SecretCube (Chart rotated move reorder act localGap Ready penalty)
open OrderLabel (visible tail order markAt)
open NativeFixedBody (patch setBody)
open SecretCube (release tags piece)

/-! ## Keeping one group in a fixed order while setting the responses -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Col" => Fin (count k)
local notation "Body" => Correction.Affine.Body k
local notation "Tickets" => Bits u

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))

local notation "Pos" => Fin (dimension k)
local notation "frozen" p:arg y:arg D:arg => NativeFixedBody.test k p y y D
local notation "sit" p:arg y:arg X:arg => setBody k p y y X
local notation "irow" a:arg j:arg t:arg => L (a,Fin.succ j,t)
def Reads (b : ℕ) (v : Body) (D : offer) :=
  ∃ H : Obs → (Tickets) → Fin b, ∀ X Y, X.2 = v → Y.2 = v →
    release k L X = release k L Y →
    H (visible k L X) (order k L X) = H (visible k L Y) (order k L Y) →
    accept (rawTest D) X = accept (rawTest D) Y

theorem agree (X Y : Obs) (hr : release k L X = release k L Y) (a : Fin u)
    (ho : order k L X a = order k L Y a) (t : Bool) :
    piece k L X a t = piece k L Y a t := by
  have he := congrFun (Prod.mk.inj hr).2 a
  simp only [WordSwap.values,Prod.mk.injEq] at he
  have hs : (SecretCube.index k L X a false = SecretCube.index k L Y a false ∧
      SecretCube.index k L X a true = SecretCube.index k L Y a true) ∨
      (SecretCube.index k L X a false = SecretCube.index k L Y a true ∧
      SecretCube.index k L X a true = SecretCube.index k L Y a false) := by omega
  have ht : tags k L X a = tags k L Y a := by
    rcases hs with h | h
    · simp only [SecretCube.tags,h.1,h.2]
    have h₁ := OrderLabel.swap_marker k L X Y a _ _ h.1
    have h₂ := OrderLabel.swap_marker k L X Y a _ _ h.2
    by_cases hx : markAt k L Y.1 a false = markAt k L Y.1 a true
    · simpa only [order,h₁,h₂,hx,ite_true] using ho
    simp only [order,h₁,h₂,ite_eq_right hx,ite_eq_right (Ne.symm hx),decide_eq_decide] at ho
    omega
  have h := WordSwap.ordered_values (congrFun (Prod.mk.inj hr).2 a) ht
  apply SecretCube.number_injective
  cases t
  · exact h.1
  exact h.2

theorem frozen_accept (p : Pos) (v : Body) (D : offer) (X : Obs) :
    accept (rawTest (frozen p v D)) X = accept (rawTest D) (sit p v X) := by
  rcases X with ⟨A,y⟩
  simp only [NativeParity.accept,liftObserver,NativeFixedBody.test_save,setBody]

theorem cell (p : Pos) (v : Body) (X : Obs) (r : Pos) (c : Col) :
    (sit p v X).1 r c = X.1 r c + (Pi.single p (v c-X.2 c) : Fin N → ZMod q) r := rfl

theorem visible_entry (X : Obs) (r : Pos) (c : Col) :
    (visible k L X).1 r c =
      if Control k c ∧ r ∈ Set.range (tail L) then 0 else X.1 r c := rfl

theorem frozen_visible (a : Fin u) (j : Fin l) (t : Bool) (v : Body) (X : Obs) :
    visible k L (sit (irow a j t) v X) = visible k L (sit (irow a j t) v (visible k L X)) := by
  apply Prod.ext
  · apply Matrix.ext
    intro r c
    by_cases hc : Control k c
    · by_cases hr : r ∈ Set.range (tail L)
      · simp only [visible,ite_eq_left (And.intro hc hr)]
      have hh : r ≠ irow a j t := fun he ↦ hr ⟨(a,j,t),he.symm⟩
      simp only [visible_entry,cell,Pi.single_eq_of_ne hh,hr,and_false,ite_false]
    simp only [visible_entry,cell,hc,false_and,ite_false]
    rw [show (visible k L X).2 c = X.2 c by simp [visible,hc]]
  rfl

end

/-! ## Changing one mask row without disturbing the other orders -/

section

variable (k : ℕ) {u l : ℕ}
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Body" => Correction.Affine.Body k
local notation "Tickets" => Bits u

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))

local notation "frozen" p:arg y:arg D:arg => NativeFixedBody.test k p y y D
variable (a : Fin u) (j : Fin l) (t : Bool) (v : Correction.Affine.Body k)
local notation "here" => L (a,j.succ,t)
local notation "setAt" X:arg => setBody k (L (a,j.succ,t)) v v X

theorem piece_update (X : Obs) (i : Fin u) (b : Bool) :
    piece k L (setAt X) i b = fun r c ↦ piece k L X i b r c +
      if Control k c ∧ L (i,r,b) = here then v c-X.2 c else 0 := by
  funext r c
  by_cases hc : Control k c
  · by_cases he : L (i,r,b) = here
    · simp only [piece,RowSwap.row,ite_eq_left hc,cell,he,Pi.single_eq_same,
        and_true]
    simp only [piece,RowSwap.row,ite_eq_left hc,cell,Pi.single_eq_of_ne he,he,and_false,ite_false]
  simp [piece,RowSwap.row,hc]

theorem away (X : Obs) (i : Fin u) (hi : i ≠ a) (b : Bool) :
    piece k L (setAt X) i b = piece k L X i b := by
  have hh (r : Fin (l+1)) : L (i,r,b) ≠ here := L.injective.ne (fun h ↦ hi (Prod.mk.inj h).1)
  simp only [piece_update,hh,and_false,ite_false,add_zero]

theorem order_away (X : Obs) (i : Fin u) (hi : i ≠ a) :
    order k L (setAt X) i = order k L X i := by
  have he (b : Bool) : markAt k L (setAt X).1 i b = markAt k L X.1 i b := by
    have hh : L (i,0,b) ≠ here := L.injective.ne (fun h ↦ hi (Prod.mk.inj h).1)
    simp only [markAt,cell,Pi.single_eq_of_ne hh,add_zero]
  simp only [order,he,SecretCube.tags,SecretCube.index,away k L a j t v X i hi]
  rfl

theorem updated (X Y : Obs) (hr : release k L X = release k L Y)
    (ho : order k L X a = order k L Y a) :
    release k L (setAt X) = release k L (setAt Y) ∧
      order k L (setAt X) a = order k L (setAt Y) a := by
  have hb : X.2 = Y.2 := congrArg (fun Z ↦ Z.1.2) hr
  have he (b : Bool) : piece k L (setAt X) a b = piece k L (setAt Y) a b := by
    rw [piece_update,piece_update,agree k L X Y hr a ho,hb]
  constructor
  · apply Prod.ext
    · refine Prod.ext (Matrix.ext fun r c ↦ ?_) rfl
      have hh := congrArg (fun Z ↦ Z.1.1 r c) hr
      simp only [release,SecretCube.outsideRows] at hh ⊢
      split
      · rfl
      next hx =>
        simp only [ite_eq_right hx] at hh
        rw [cell,cell,hh,hb]
    funext i
    by_cases hi : i = a
    · subst i
      simp only [release,SecretCube.index,he]
    simp only [release,SecretCube.index,away k L a j t v _ i hi]
    exact congrFun (Prod.mk.inj hr).2 i
  have hm (b : Bool) : markAt k L (setAt X).1 a b = markAt k L (setAt Y).1 a b := by
    have ht := congrFun (congrFun (he b) 0) (OrderLabel.column k)
    simpa only [markAt,piece,RowSwap.row,ite_eq_left (OrderLabel.is_control k)] using
      congrArg ZMod.val ht
  simp only [order,hm,SecretCube.tags,SecretCube.index,he]
  rfl

theorem recovered_order (X : Obs) :
    Function.update (order k L X) a (order k L (setAt X) a) = order k L (setAt X) := by
  funext i
  by_cases hi : i = a
  · simp [hi]
  rw [Function.update_of_ne hi,order_away k L a j t v X i hi]

theorem reads (D : offer) (h : Reads k L b v D) :
    OrderLabel.Reads k L (2*b^2) (frozen here v D) := by
  obtain ⟨H,hH⟩ := h
  let f := fun (Y : Obs) (x : Tickets) ↦
    (x a,fun y : Bool ↦ H (visible k L (setAt Y)) (Function.update x a y))
  let e : Bool × (Bool → Fin b) ≃ Fin (2*b^2) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun Y x ↦ e (f Y x),?_⟩
  intro X Y hr he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (e.injective he)
  change order k L X a = order k L Y a at h₁
  obtain ⟨h₃,h₄⟩ := updated k L a j t v X Y hr h₁
  rw [frozen_accept,frozen_accept]
  refine hH _ _ rfl rfl h₃ ?_
  have heq := congrFun h₂ (order k L (setAt X) a)
  change H (visible k L (setAt (visible k L X)))
      (Function.update (order k L X) a (order k L (setAt X) a)) =
    H (visible k L (setAt (visible k L Y)))
      (Function.update (order k L Y) a (order k L (setAt X) a)) at heq
  rw [← frozen_visible,← frozen_visible,recovered_order,h₄,recovered_order] at heq
  exact heq

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseLabel
