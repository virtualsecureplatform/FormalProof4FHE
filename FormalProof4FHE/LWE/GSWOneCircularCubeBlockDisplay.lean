import FormalProof4FHE.LWE.GSWOneCircularCubeProbeSecurity

/-! # Conditional security after moving the internal products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CubeBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeCube (PullsBack Room)
open CubeProbe (Low)
open OuterLWE (value)
open PairBalance (test)
open NativeShift (shifted)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
open ActiveSet (remove)
open ActiveProducts (correction)
open PhaseTangent (place)
open FreeSet (aux)
open LabeledProjection (Simulates)

/-! ## A block of free bits inside the stored key -/

section

variable {k n u r a b l t : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "free" => Bits n
local notation "out" => Bits u
local notation "Rows" => Finset (Fin (dimension k))

variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))

def key (v : out) (x : free) : Ks := Restriction.join e Bool (x,v)

def chosen (x : free) : Rows := Finset.univ.filter fun i ↦ Core.pad e x i = true

theorem pull (G : Type) [AddCommGroup G] (v : out) : PullsBack G (key e v) := by
  intro T
  refine ⟨Restriction.join e G (T,0),0,fun x ↦ ?_⟩
  unfold LeftoverHash.binarySubsetSum
  conv_lhs => rw [← e.sum_comp,Fintype.sum_sum_type]
  simp [key,Restriction.join]

theorem selected (x : free) (i : Fin n) : e (.inl i) ∈ chosen e x ↔ x i = true := by
  simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and]
  simp [Core.pad,Restriction.join]

theorem exterior (x : free) (i : Fin u) : e (.inr i) ∉ chosen e x := by
  simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and]
  simp [Core.pad,Restriction.join]

theorem flip (v : out) (x : free) :
    FreshSphere.flip (key e v x) (chosen e x) = key e v (fun _ ↦ false) := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i with
  | inl i => cases h : x i <;> simp [FreshSphere.flip,selected,key,Restriction.join,h]
  | inr i => simp [FreshSphere.flip,exterior,key,Restriction.join]

theorem unsigned (v : out) (x : free) :
    SparseClique.shift k (key e v x) (chosen e x) = remove k (chosen e x) := by
  have he : SparseClique.direction (modulus k) (key e v x) (chosen e x) =
      SparseClique.direction (modulus k) (fun _ ↦ true) (chosen e x) := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | inl i => cases h : x i <;> simp [SparseClique.direction,selected,key,Restriction.join,h]
    | inr i => simp [SparseClique.direction,exterior]
  rw [remove,SparseClique.shift,SparseClique.shift,he]

end

/-! ## Moving the high pair products into a translated reader -/

section

variable {k n u r a b l t : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "free" => Bits n
local notation "out" => Bits u
local notation "wire" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))

variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))
open IntervalDepth (law)

noncomputable def display (F : free → offer) (x : free) :=
  shifted k (F x) (0,correction k (chosen e x))

theorem at_view (F : free → offer) (x : free) (X : Obs) :
    test k (display e F x) X = test k (F x) (X + (0,correction k (chosen e x))) := by
  simp only [display,PairBalance.test,NativeShift.shifted,unpack,readView_storeTranscript]

theorem restored (F : free → offer) (x : free) (s : Ks) :
    value k µ (display e F x) s (0,sig s - correction k (chosen e x)) =
      law k µ mark s (F x) := by
  rw [IntervalDepth.real_signal,PhaseTangent.stored,OuterLWE.eval,OuterLWE.eval]
  exact Finset.expect_congr rfl fun _ _ ↦ congrArg (expectation _) (funext fun _ ↦ by
    rw [at_view,add_assoc,show ((0,sig s - correction k (chosen e x)) +
      (0,correction k (chosen e x)) : Obs) = (0,sig s) by apply Prod.ext <;> simp])

noncomputable def center (v : out) := place k (key e v (fun _ ↦ false))

theorem moved (F : free → offer) (v : out) (x : free) :
    |law k µ mark (key e v x) (F x) -
      value k µ (display e F x) (key e v x) (center e v)| ≤ toll := by
  rw [← restored e F x,center,← flip e v x,PhaseTangent.realize,unsigned,PhaseTangent.stored]
  exact ActiveProducts.erase k _ _ _

theorem fixed_uniform (F : free → offer) (x : free) :
    score fair (display e F x) = score fair (F x) :=
  NativeShift.shift_ideal k _ _

theorem gates (P : Polynomial ℕ) {F : free → offer}
    (hf : ∀ x, Mixture wire (F x) (P.eval k)) (x : free) :
    Mixture wire (display e F x) ((queryPoly P).eval k) :=
  NativeShift.shifted_gates k P _ (hf x) _

end

/-! ## Conditional comparison for any assignment outside the block -/

section

variable {k n u r a b l t : ℕ}
local notation "free" => Bits n
local notation "out" => Bits u
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))

variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))
open IntervalDepth (law)

variable (P : Polynomial ℕ) {F : Bits n → ViewObserver k}
    (hf : ∀ x, Mixture (wires k) (F x) (P.eval k))
    (hi : (dimension k+1)^(aux k) ≤ 2^l)
    (hr : Room n (r+1) (r+1+1) b (a+1+l+t))
    {ε : ℝ} (he : 0 ≤ ε)
    (hu : ∀ D : ViewObserver k, Mixture (wires k) D ((P + queryPoly P).eval k) → Simulates k D ε)

include hf hi hr he hu in
theorem real (hd : Low (display e F) r b a) (v : out) :
    (𝔼 x, |law k µ mark (key e v x) (F x) - score fair (F x)|) ≤
      toll + CubeProbe.error k r t ε := by
  have hg (x) : Mixture wire (display e F x) ((P + queryPoly P).eval k) :=
    PhaseTangent.enlarge k (gates e P hf x) (by rw [Polynomial.eval_add]; omega)
  have h := CubeProbe.absolute (pull e _ v) hd hi hr he hu hg (center e v)
  refine le_trans ?_ (add_le_add le_rfl h)
  conv_rhs => rw [← Finset.expect_const (ι := free) Finset.univ_nonempty toll,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [fixed_uniform]
  exact (abs_sub_le _ _ _).trans (add_le_add (moved e F v x) le_rfl)

include hf hi hr he hu in
theorem zero (hd : Low F r b a) (v : out) :
    (𝔼 x, |law k µ 0 (key e v x) (F x) - score fair (F x)|) ≤
      CubeProbe.error k r t ε := by
  have hg (x) : Mixture wire (F x) ((P + queryPoly P).eval k) :=
    PhaseTangent.enlarge k (hf x) (by rw [Polynomial.eval_add]; omega)
  exact CubeProbe.absolute (pull e _ v) hd hi hr he hu hg 0

end

end FormalProof4FHE.LWE.GSWOneCircular.CubeBlock
