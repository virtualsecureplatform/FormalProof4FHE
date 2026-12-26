import FormalProof4FHE.LWE.GSWOneCircularNativeIntervalSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativePivotWords

/-! # Normalizing one response bit per chosen GSW control -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTag
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeSketch (residual centered deviation total)
open NativeFixedBody (fixed uniform test)
open GSWQuadraticPreimageGSW
open NativeXor (Fits val bit)
open GSWBinaryRandomization (Monomial monomialValue)
open Parity (combine)
open NativeClique (Flat)
open NativePivot (low write)
open NativePad (field field_level field_public)

/-! ## A reversible change of coordinates on the stored responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)
local notation "gshape" => shape (native k) N (publicSamples k)

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

local notation "Col" => Fin (count k)
local notation "Levels" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

def lowest : Levels := ⟨0,by change 0 < (k+1)^2; positivity⟩

def direct (i : Pos) : Col := levelRow k (i,0) (lowest k)

theorem overwrite (x : R) (t : Bool) :
    x - val (low k x) + val t = write k x t := by
  conv => lhs; lhs; lhs; rw [← NativePivot.write_low k x]
  cases low k x <;> cases t <;> simp [write,val]

def tags (b : Body) : Ks := fun i ↦ low k (b (direct k i))

def deposit (t : Ks) : Body := fun c ↦ match field k c with
  | some (i,j,l) => if i ∈ U ∧ j = 0 ∧ l = lowest k then val (t i) else 0
  | none => 0

noncomputable def offset (t : Ks) : Body := deposit k U t - NativeClique.correction k U t

noncomputable def project (b : Body) := b - offset k U (tags k b)

noncomputable def move (s : Ks) (b : Body) :=
  project k U b + offset k U (combine s (tags k b))

theorem direct_value (i : Pos) (hi : i ∈ U) (t : Ks) :
    offset k U t (direct k i) = val (t i) := by
  have hs : gshape (direct k i) = .linear i := by
    simp [direct,shape,GSWMixedRandomization.jointShape,GSWBinaryRandomization.selfKeyShape,
      levelRow,selfKeyPosition_selfKeyColumn]
  simp only [offset,Pi.sub_apply,NativeClique.correction,hs]
  simp [direct,deposit,field_level,hi,NativeClique.selected]

theorem tags_move (s : Ks) (b : Body) (i : Pos) (hi : i ∈ U) :
    tags k (move k U s b) i = combine s (tags k b) i := by
  change low k ((project k U b + offset k U (combine s (tags k b))) (direct k i)) = _
  rw [Pi.add_apply,project,Pi.sub_apply,direct_value k U i hi,direct_value k U i hi]
  rw [show tags k b i = low k (b (direct k i)) by rfl,overwrite,NativePivot.low_write]

theorem offset_agree {x y : Ks} (h : ∀ i ∈ U, x i = y i) :
    offset k U x = offset k U y := by
  have hs (m : Monomial N) : NativeClique.selected k U x m ↔ NativeClique.selected k U y m := by
    cases m with
    | zero | linear => exact Iff.rfl
    | quadratic i j =>
      by_cases hi : i ∈ U
      · by_cases hj : j ∈ U
        · simp only [NativeClique.selected,h i hi,h j hj]
        simp [NativeClique.selected,hj]
      simp [NativeClique.selected,hi]
  funext c
  simp only [offset,Pi.sub_apply,NativeClique.correction,hs]
  unfold deposit
  split
  · split
    · rename_i he
      rw [h _ he.1]
    rfl
  rfl

theorem project_move (s : Ks) (b : Body) :
    project k U (move k U s b) = project k U b := by
  unfold project
  rw [offset_agree k U (tags_move k U s b)]
  change (project k U b + _) - _ = _
  exact add_sub_cancel_right _ _

theorem twice (s : Ks) : Function.Involutive (move k U s) := by
  intro b
  have ht : offset k U (combine s (tags k (move k U s b))) = offset k U (tags k b) := by
    apply offset_agree
    intro i hi
    simp [Parity.combine,tags_move k U s b i hi]
  change project k U (move k U s b) + _ = b
  rw [project_move,ht,project,sub_add_cancel]

noncomputable def shift (s : Ks) : Equiv.Perm Body :=
  ⟨move k U s,move k U s,twice k U s,twice k U s⟩

def missing (b : Body) : (↥U → Bool) := fun i ↦ tags k b i

theorem injective : Function.Injective (fun b ↦ (project k U b,missing k U b)) := by
  intro x y he
  obtain ⟨hp,ht⟩ := Prod.mk.inj he
  have ho := offset_agree k U (x := tags k x) (y := tags k y)
    (fun i hi ↦ congrFun ht ⟨i,hi⟩)
  rw [project,project,ho] at hp
  exact sub_left_injective hp

theorem project_direct (b : Body) (i : Pos) (hi : i ∈ U) :
    project k U b (direct k i) = write k (b (direct k i)) false := by
  rw [project,Pi.sub_apply,direct_value k U i hi,← overwrite]
  simp [tags,val]
  rfl

theorem project_public (b : Body) (i : Fin pub) :
    project k U b (row i) = b (row i) := by
  have hs : gshape (row i) = .zero := by
    simp [shape,GSWMixedRandomization.jointShape,publicColumn]
  simp [project,offset,deposit,field_public,NativeClique.correction,hs,NativeClique.selected]

theorem project_product (b : Body) (i j : Pos) (l : Levels) :
    project k U b (levelRow k (i,j.succ) l) =
      b (levelRow k (i,j.succ) l) + NativeClique.correction k U (tags k b)
        (levelRow k (i,j.succ) l) := by
  have h (c : Col) (hc : field k c = some (i,j.succ,l)) :
      project k U b c = b c + NativeClique.correction k U (tags k b) c := by
    simp [project,offset,deposit,hc]
  exact h _ (field_level k i j.succ l)

end

/-! ## Affine phases for each fixed response vector -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "Q" => StoredParity.signal (native k) pub

variable (T : Finset (Fin (dimension k)))

local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
local notation "Tag" => NativeHints.Label k T

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

local notation "Col" => Fin (count k)

theorem deposit_affine (P : Ks → Prop) (c : Col) :
    Fits P (fun s ↦ deposit k U (combine s w) c) := by
  unfold deposit
  cases h : field k c with
  | none => exact NativeXor.constant 0
  | some d =>
    rcases d with ⟨i,j,l⟩
    by_cases ha : i ∈ U ∧ j = 0 ∧ l = lowest k
    · simp only [ite_eq_left ha]
      exact (bit i).flip (w i)
    simp only [ite_eq_right ha]
    exact NativeXor.constant 0

theorem affine (b : Body) (h : Flat k T U (tags k b)) :
    ∃ (A : Tag → Mask) (v : Tag → Body), ∀ s : Ks,
      Q s + b - shift k U s b =
        binaryEmbed s ᵥ* A (record k T s) + v (record k T s) := by
  have ht (l : Tag) (c : Col) : Fits (NativeClique.same k T l)
      (fun s ↦ (Q s + b - shift k U s b) c) := by
    have ha : Fits (NativeClique.same k T l)
        (fun s ↦ Q s c + NativeClique.correction k U (combine s (tags k b)) c) :=
      NativeClique.term k T U (tags k b) h l (gshape c) (gwt c)
    apply Fits.congr (((ha.sub (deposit_affine k U (tags k b) _ c)).add
      (NativeXor.constant (offset k U (tags k b) c))))
    intro s _
    change _ = (Q s + b - (b - offset k U (tags k b) + offset k U (combine s (tags k b)))) c
    simp only [Pi.sub_apply,Pi.add_apply,offset]
    abel
  unfold Fits at ht
  choose a v ha using ht
  refine ⟨fun l ↦ Matrix.of (fun i c ↦ a l c i),v,?_⟩
  intro s
  funext c
  exact ha (record k T s) c s rfl

/-- At fixed masks the observer can use all of the normalized body and a
summary of the original body. The summary need not be computable. -/
def Reads (a : ℕ) (f : ViewObserver k) :=
  ∃ K : Body → Bits a, ∀ x y, project k U x = project k U y → K x = K y →
    ∀ A, NativeHints.response k f A x = NativeHints.response k f A y

theorem visible {a : ℕ} (f : ViewObserver k) (hf : Reads k U a f) (b : Body) :
    ∃ K : Body → Bits a, ∀ s t, K (shift k U s b) = K (shift k U t b) →
      centered k f (shift k U s b) = centered k f (shift k U t b) := by
  obtain ⟨K,hK⟩ := hf
  refine ⟨K,?_⟩
  intro s t ht
  have h : project k U (shift k U s b) = project k U (shift k U t b) :=
    (project_move k U s b).trans (project_move k U t b).symm
  funext A
  simp only [centered,uniform,hK _ _ h ht]

theorem covered {a : ℕ} (hU : 2*(reserve k + a) ≤ U.card) (f : ViewObserver k)
    (hf : Reads k U a f) : NativeSketch.Covered k f Q := by
  refine ⟨shift k U,?_⟩
  intro b
  obtain ⟨J,hJ,h⟩ := NativeClique.many k U (tags k b)
  obtain ⟨A,v,hA⟩ := affine k J U b h
  obtain ⟨K,hK⟩ := visible k U f hf b
  let L := NativeHints.Label k J × Bits a
  let label := fun s ↦ (record k J s,K (shift k U s b))
  let x := fun l : L ↦ shift k U (Function.invFun label l) b
  refine ⟨L,inferInstance,?_,label,fun l ↦ A l.1,fun l ↦ v l.1,x,?_⟩
  · simpa only [L,pow_zero,one_mul] using NativeHints.extra_fit k J (b := a) (l := 0)
      (by omega) (Bits a) (by simp [Bits])
  intro s
  refine ⟨hA s,hK _ _ ?_⟩
  exact congrArg (fun l : L ↦ l.2)
    (show label s = label (Function.invFun label (label s)) from Function.apply_invFun_apply.symm)

theorem security (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop, ∃ (U : Finset (Fin (dimension i))) (a : ℕ),
      2*(reserve i + a) ≤ U.card ∧ Reads i U a (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply NativeSketch.original hl P f hf
  filter_upwards [ha] with i hi
  obtain ⟨U,a,hU,hr⟩ := hi
  exact covered i U hU _ hr

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTag
