import FormalProof4FHE.LWE.GSWOneCircularPhaseGroupsProjection

/-! # Accounting for the five signed changes to the stored view -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseTangent
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open RowColumn (change)
open PairBalance (test)
open OuterLWE (value)
open scoped ComplexConjugate
open StoredParity.Circuit.Correction
open IntervalCover (noise)
open IntervalDepth (observe)
open NativeParity (offset offset_run)
open ExposedGroups (clear)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product)
open ActiveSet (remove)
open ActiveProducts (correction)
open ExposedGroups (StableAt)
open UniformCharge (eval)

/-! ## A translation fixed by the flipped key for every sample size -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "µ" => noise k

variable {n : ℕ}
local notation "Rows" => Finset (Fin (dimension k))
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

noncomputable def place (t : Ks) : Obs := SparseClique.translate k (binaryEmbed t) 0

theorem affine (s : Ks) (A : Rows) :
    offset s (place k (FreshSphere.flip s A)) = sig s - SparseClique.shift k s A := by
  have hc : (binaryEmbed s - binaryEmbed (FreshSphere.flip s A) : V) =
      SparseClique.direction (modulus k) s A := by
    funext i
    by_cases hi : i ∈ A <;> cases hs : s i <;>
      simp [FreshSphere.flip,hi,hs,SparseClique.direction,SparseClique.sign,binaryEmbed]
  rw [SparseClique.shift,← signal_product,← hc,← mulVec_sub,SparseClique.linearize,mulVec_sub]
  simp only [place,SparseClique.translate,offset,vecMul_neg,vecMul_transpose,mulVec_mulVec]
  abel

theorem realize (s : Ks) (A : Rows) (D : offer) :
    value k µ D s (place k (FreshSphere.flip s A)) =
      observe k µ D s (sig s - SparseClique.shift k s A) := by
  rw [OuterLWE.value,offset_run,affine]
  rfl

def sectionAt (s : Ks) (A : Rows) (b' : Bool) := A.filter fun i ↦ s i = b'

theorem pieces (s : Ks) (A : Rows) :
    SparseClique.shift k s A =
      remove k (sectionAt k s A true) + remove k (sectionAt k s A true) +
      remove k (sectionAt k s A false) + remove k (sectionAt k s A false) -
      remove k A := by
  funext c
  simp only [Pi.sub_apply,Pi.add_apply]
  refine NativePad.columns k (P := fun j ↦ SparseClique.shift k s A j =
    remove k (sectionAt k s A true) j + remove k (sectionAt k s A true) j +
    remove k (sectionAt k s A false) j + remove k (sectionAt k s A false) j -
    remove k A j) ?_ ?_ c
  · intro i
    simp [remove,SparseClique.fixed_public]
  intro i r l
  cases r using Fin.cases with
  | zero => simp [remove,SparseClique.fixed_first]
  | succ j =>
    simp only [remove,SparseClique.pair,sectionAt,Finset.mem_filter]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases he : i = j <;>
      simp [hi,hj,he]
    cases s i <;> cases s j <;> simp [SparseClique.sign]

end

/-! ## Removing the signed shift from a gated test -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "w" => width (FreeSet.index k)
local notation "Y" => Affine.Body k
local notation "µ" => noise k
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))

variable {n : ℕ}
local notation "Rows" => Finset (Fin (dimension k))
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "allOne" => (fun _ : Fin (dimension k) ↦ true)

def Fixed (A : Rows) (D : offer) :=
  ∀ U ⊆ A, ∀ X, PairBalance.test k D (X+(0,-correction k U)) = PairBalance.test k D X

theorem keep {A : Rows} {B : bag} {F D : offer}
    (hs : ∀ r, StableAt k r B F)
    (hg : ∀ X, PairBalance.test k D X = eval k F X * clear k A (B X)) :
    Fixed k A D := by
  intro U hu y
  let x := y+(0,-correction k U)
  change PairBalance.test k D x = _
  rw [hg,hg]
  by_cases h : Disjoint A (B x) ∨ Disjoint A (B y)
  · have hd := h.imp (fun h ↦ Disjoint.mono_left hu h) (fun h ↦ Disjoint.mono_left hu h)
    obtain ⟨hf,hb⟩ := hs U.card U rfl y x rfl hd
    rw [hf,hb]
  push Not at h
  simp [clear,h.1,h.2]

theorem stored (D : offer) (s : Ks) (v : Y) :
    observe k µ D s v = value k µ D s (0,v) := rfl

theorem exact_move {A U : Rows} {D : offer} (hf : Fixed k A D) (hu : U ⊆ A)
    (s : Ks) (v : Y) :
    observe k µ D s (v-correction k U) = observe k µ D s v := by
  rw [stored,stored,OuterLWE.eval,OuterLWE.eval]
  refine Finset.expect_congr rfl fun X _ ↦ congrArg (expectation _) (funext fun f ↦ ?_)
  rw [show (0,v-correction k U) = ((0,v)+(0,-correction k U) : Obs) by
    apply Prod.ext <;> simp [sub_eq_add_neg]]
  rw [← add_assoc,hf U hu]

theorem subtract {A U : Rows} {D : offer} (hf : Fixed k A D) (hu : U ⊆ A)
    (s : Ks) (v : Y) :
    |observe k µ D s (v-remove k U) - observe k µ D s v| ≤ toll := by
  have he : v - correction k U = v - remove k U + IntervalBits.low k U w allOne := by
    rw [IntervalBits.low,← ActiveProducts.split,ActiveProducts.correction]
    abel
  rw [abs_sub_comm,← exact_move k hf hu s v,he,stored,stored]
  have ha : (0,v - remove k U + IntervalBits.low k U w allOne) =
      ((0,v - remove k U)+(0,IntervalBits.low k U w allOne) : Obs) := by
    apply Prod.ext <;> simp
  rw [ha]
  exact FourProbe.flood k D s _ _ (IntervalBits.low_bound k U w allOne)

theorem insert {A U : Rows} {D : offer} (hf : Fixed k A D) (hu : U ⊆ A)
    (s : Ks) (v : Y) :
    |observe k µ D s (v+remove k U) - observe k µ D s v| ≤ toll := by
  simpa only [add_sub_cancel_right, abs_sub_comm] using subtract k hf hu s (v+remove k U)

theorem cancel {A : Rows} {D : offer} (hf : Fixed k A D) (s : Ks) :
    |value k µ D s (place k (FreshSphere.flip s A)) - value k µ D s (0,sig s)| ≤ 5*toll := by
  let U := sectionAt k s A true
  let T := sectionAt k s A false
  have hu : U ⊆ A := Finset.filter_subset _ _
  have ht : T ⊆ A := Finset.filter_subset _ _
  let a := sig s + remove k A
  let b' := a - remove k U
  let c := b' - remove k U
  let y := c - remove k T
  have he : sig s - SparseClique.shift k s A = y - remove k T := by
    rw [pieces]
    unfold y c b' a T U
    abel
  rw [realize,he,← stored]
  have h₁ := abs_le.mp (insert k hf (Finset.Subset.refl A) s (sig s))
  have h₂ := abs_le.mp (subtract k hf hu s a)
  have h₃ := abs_le.mp (subtract k hf hu s b')
  have h₄ := abs_le.mp (subtract k hf ht s c)
  have h₅ := abs_le.mp (subtract k hf ht s y)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseTangent
