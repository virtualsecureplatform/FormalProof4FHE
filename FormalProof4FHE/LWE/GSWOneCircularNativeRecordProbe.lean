import FormalProof4FHE.LWE.GSWOneCircularRecordEnergyProbe

/-! # The exact fresh GSW phase and records of adaptive pair reads -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRecord

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

/-! ## The correction supported on the recorded GSW pair columns -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Cols" => Fin (count k)
local notation "fix" => observe k
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

local notation "Graph" => Pairs (dimension k)
local notation "atKey" => NativeMarks.offset k ∅ ∅

theorem columns (P : Cols → Prop)
    (h₁ : ∀ a : Fin Pub, P (publicColumn (native k) (n := N) (p := Pub) a))
    (h₂ : ∀ (i : Pos) (b : Dig), P (levelRow k (i,0) b))
    (h₃ : ∀ (i j : Pos) (b : Dig), P (levelRow k (i,j.succ) b)) (c : Cols) : P c := by
  unfold count errorCount at c
  refine Fin.addCases h₁ (fun u ↦ ?_) c
  let a := selfKeyPosition N (TFHE.Gadget.Base.Parameters.levels (native k)) u
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = u := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  have hh (i : Pos) (j : Fin (N+1)) (b : Dig) : P (levelRow k (i,j) b) :=
    Fin.cases (h₂ i b) (fun v ↦ h₃ i v b) j
  have hx := hh a.1 a.2.1 a.2.2
  rw [levelRow,he] at hx
  exact hx

noncomputable def delta (t : Ks) (T : Graph) : Y :=
  fun c ↦ if keep k T c then shift k t allBits c else 0

theorem active_eq (t : Ks) (U : set) :
    delta k t (active U) = shift k (FreshSphere.flip t U) U := by
  funext c
  refine columns k (fun c ↦ delta k t (active U) c =
    shift k (FreshSphere.flip t U) U c) ?_ ?_ ?_ c
  · intro a
    simp [delta,SparseClique.fixed_public]
  · intro i b
    simp [delta,SparseClique.fixed_first]
  intro i j b
  by_cases hij : i = j
  · subst j
    simp [delta,SparseClique.pair]
  unfold delta
  rw [NativeMarks.keep_pair k (active U) i j hij b,PairRecord.slot]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    simp [SparseClique.pair,hij,hi,hj,FreshSphere.flip,
      SparseClique.sign]
  cases ht : t i <;> cases hs : t j <;> simp

noncomputable def effect (t : Ks) (U : set) : obs :=
  atKey t 0 + (0,delta k t (active U))

theorem off (t : Ks) (z : Y) : atKey t z = atKey t 0 + (0,z) := by
  rw [NativeMarks.offset,NativeMarks.offset,Prod.mk_add_mk,add_zero]
  refine Prod.ext ?_ ?_
  · rfl
  change NativeMarks.bias k (NativeMarks.anchor k ∅ ∅ t) z =
    NativeMarks.bias k (NativeMarks.anchor k ∅ ∅ t) 0 + z
  funext c
  simp [NativeMarks.bias,NativeMarks.biasAt]

theorem real (D : offer) (t : Ks) (U : set) :
    fix D (FreshSphere.flip t U) (FreshSphere.flip t U) =
      score (translated k (FreshSphere.flip t U) (effect k t U)) D := by
  let s := FreshSphere.flip t U
  have hv : ∅ ⊆ U := Finset.empty_subset _
  have hc : covers (indicator U) ∅ ∅ := by simp [covers]
  have hh := NativeMarks.identity k s U ∅ ∅ hv hc (shift k s U) D
  have he : NativeMarks.change k ∅ s U = shift k s U := by
    funext
    simp [NativeMarks.change,NativeMarks.keep]
  rw [he,sub_add_cancel,show FreshSphere.flip s U = t from HiddenPositions.undo _ _] at hh
  rw [off k t (shift k s U)] at hh
  rw [genuine_body,effect,active_eq]
  exact hh

end

/-! ## Access to every mask and all responses outside the off-diagonal pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Cols" => Fin (count k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "Graph" => Pairs (dimension k)
local notation "SetView" => StoredParity.Circuit.View k → Pairs (dimension k)

/-- The reader can use all masks. Only responses for pairs of distinct
secret positions have to be recorded. -/
def Agree (G : Graph) (X Z : obs) :=
  X.1 = Z.1 ∧
    (∀ i : Fin Pub, X.2 (publicColumn (native k) (n := N) (p := Pub) i) =
      Z.2 (publicColumn (native k) (n := N) (p := Pub) i)) ∧
    (∀ (i : Pos) (b : Dig), X.2 (levelRow k (i,0) b) = Z.2 (levelRow k (i,0) b)) ∧
    (∀ (i : Pos) (b : Dig), X.2 (levelRow k (i,i.succ) b) =
      Z.2 (levelRow k (i,i.succ) b)) ∧
    ∀ (i j : Pos) (h : i ≠ j) (b : Dig), Triangle.slot i j h ∈ G →
      X.2 (levelRow k (i,j.succ) b) = Z.2 (levelRow k (i,j.succ) b)

def Records (G : SetView) (D : offer) :=
  ∀ X Z : obs, Agree k (G (save X)) X Z →
    G (save X) = G (save Z) ∧ test k D X = test k D Z

noncomputable def put (X : obs) (t : Ks) (S : Graph) := X + (0,delta k t S)

theorem put_at (X : obs) (t : Ks) (S : Graph) (c : Cols) :
    (put k X t S).2 c = X.2 c + delta k t S c := rfl

theorem agree (X : obs) (t : Ks) (S T G : Graph)
    (h : S ∩ G = T ∩ G) : Agree k G (put k X t S) (put k X t T) := by
  have hx (c : Cols) (hc : delta k t S c = delta k t T c) :
      (put k X t S).2 c = (put k X t T).2 c := congrArg (X.2 c + ·) hc
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro i
    apply hx (publicColumn (native k) (n := N) (p := Pub) i)
    simp [delta,SparseClique.fixed_public]
  · intro i b
    apply hx (levelRow k (i,0) b)
    simp [delta,SparseClique.fixed_first]
  · intro i b
    apply hx (levelRow k (i,i.succ) b)
    simp [delta,SparseClique.pair]
  intro i j hij b hg
  have he : Triangle.slot i j hij ∈ S ↔ Triangle.slot i j hij ∈ T := by
    have ha : Triangle.slot i j hij ∈ S ∩ G ↔ Triangle.slot i j hij ∈ T ∩ G := by rw [h]
    simpa only [Finset.mem_inter,hg,and_true] using ha
  apply hx (levelRow k (i,j.succ) b)
  unfold delta
  rw [NativeMarks.keep_pair k S i j hij b,NativeMarks.keep_pair k T i j hij b]
  by_cases hs : Triangle.slot i j hij ∈ S
  · rw [ite_eq_left hs,ite_eq_left (he.mp hs)]
  rw [ite_eq_right hs,ite_eq_right (mt he.mpr hs)]

noncomputable def list (G : SetView) (X : obs) (t : Ks) (S : Graph) := G (save (put k X t S))

noncomputable def decision (D : offer) (X : obs) (t : Ks) (S : Graph) := test k D (put k X t S)

theorem stable {G : SetView} {D : offer} (hr : Records k G D) (X : obs) (t : Ks) :
    PairRecord.Stable (list k G X t) (decision k D X t) :=
  fun S T h ↦ hr _ _ (agree k X t S T _ h)

theorem unit (D : offer) (X : obs) (t : Ks) (S : Graph) :
    |decision k D X t S| ≤ 1 := by
  rw [decision,test,abs_of_nonneg ENNReal.toReal_nonneg,← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

end

/-! ## A bound after restricting the number of active responses inspected -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Pos" => Fin (dimension k)
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "set" => Finset (Fin (dimension k))

local notation "tiny" => (1/2:ℝ)^k

local notation "SetView" => StoredParity.Circuit.View k → Pairs (dimension k)

noncomputable def limit (d : ℕ) (G : SetView) (U : set) (D : offer) : offer := fun X ↦
  if (active U ∩ G X).card ≤ d then D X else pure false

theorem reading (d : ℕ) (G : SetView) (U : set) (D : offer) (X : obs) :
    test k (limit k d G U D) X =
      if (active U ∩ G (save X)).card ≤ d then test k D X else 0 := by
  unfold test limit
  split <;> simp

theorem record (d : ℕ) (G : SetView) (U : set) (D : offer) (X : obs) (t : Ks) :
    test k (limit k d G U D) (put k X t (active U)) =
      trim d (active U) (list k G X t) (decision k D X t) := by
  rw [reading,trim]
  rfl

variable {r b : ℕ} [NeZero r] [NeZero b] {J : Type} [Fintype J]

theorem probe_bound {h c d m₀ j : ℕ} [NeZero h]
    (e : Fin r × Fin b ↪ Pos) (t : Ks)
    {G : SetView} {D : offer} (hg : Records k G D)
    (key : Draw r b → Ks) (tag : Draw r b → J) (X : J → Ks → obs)
    (hi : Function.Injective key) (hs : RecordEnergy.Fits k r b c (Fintype.card J))
    (hr : h ≤ r) (hh : 2 ≤ h) (hm : 48*r^2 ≤ m₀^2*h) (hb : h+m₀*j ≤ c) :
    (𝔼 i, |probe (key i) (fun z ↦
      test k (limit k d G (support e i) D)
        (put k (X (tag i) z) t (active (support e i))))|) ≤
        PairRecord.price N d m₀ j tiny := by
  let F (p : Draw r b × Ks) := list k G (X (tag p.1) p.2) t
  let B (p : Draw r b × Ks) := decision k D (X (tag p.1) p.2) t
  have hF : RecordEnergy.Knows tag F := by
    intro i j he z
    simp only [F,he]
  have hB : RecordEnergy.Knows tag B := by
    intro i j he z
    simp only [B,he]
  simp_rw [record]
  exact RecordEnergy.diagonal e key tag F B hi hF hB
    (fun _ _ ↦ unit _ _ _ _ _) (fun _ ↦ stable k hg _ t) hs hr hh hm hb

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRecord
