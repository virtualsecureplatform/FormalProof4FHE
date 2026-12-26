import FormalProof4FHE.LWE.GSWOneCircularNativeAdaptiveTransfer

/-! # Selecting a block at a leaf of the observation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAdaptive
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open FormalProof4FHE.BlockBinary
open Mini.Remix (atRoot)
open NativeMeasure (law real_law)
open NativeHints (translated)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy uses minimum miss failure)
open Switch.Slice.Partial.Graph.Gates.Unread (loss failure_bound negligible_loss)
open NativeInterior (outside outside_fixed Avoids Available)
open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)

/-! ## Blocks selected after adaptive mask queries -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "view" => StoredParity.Circuit.View k

open NativeBlock (Price Apart Consistent shortfall)

local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "tap" f:arg => (fun X : StoredParity.Circuit.View k ↦ (pure (f X) : ProbComp Bool))
local notation "stop" A:arg => (fun _ : Bits (dimension k) ↦ A)

variable {I L : Type}

open Switch.Slice.Partial.Graph.Gates.Unread (visible)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (ones)
local notation "Pairs" => Triangle.Index (dimension k)
local notation "Table" => Entries (dimension k)

/-- At each leaf the recorded rows determine both the leaf and the
answer when all bodies and all untagged masks are held fixed. -/
def Follows (f : Fn) (a : view → L) (V : L → Table) :=
  ∀ (X Y : Obs), visible g pub (V (a (save X))) X Y →
    a (save Y) = a (save X) ∧ f (save Y) = f (save X)

noncomputable def slice (f : Fn) (b : Bool) (a : view → L) (l : L) :=
  pick f b (fun x ↦ decide (a x = l))

theorem symm {X Y : Obs} {V : Table} (hv : visible g pub V X Y) :
    visible g pub V Y X := ⟨hv.1.symm,fun i c h ↦ (hv.2 i c h).symm⟩

theorem follows_slice (f : Fn) (a : view → L) (V : L → Table)
    (h : Follows k f a V) (b : Bool) (l : L) :
    uses g pub (slice k f b a l) (V l) := by
  intro X Y hv
  by_cases hl : a (save X) = l
  · obtain ⟨he,hr⟩ := h X Y (by rw [hl]; exact hv)
    simp only [slice,pick,answer,he,hr]
  have hn : a (save Y) ≠ l := by
    intro he
    obtain ⟨hu,_⟩ := h Y X (by rw [he]; exact symm k hv)
    exact hl (hu.trans he)
  simp [slice,pick,hl,hn]

/-- Count the block itself as read. Unread witnesses to the change
of variables will then involve only the exterior. -/
def Padded (A : Cells) (V : Table) := ∀ u, A ⊆ rows V u

theorem available_iff (A : Cells) (V : Table) (hv : Padded k A V) (s t : Ks)
    (ht : Apart A s t) : Available k V t ↔ Available k V s := by
  have he (u : Pairs) : ones t ⊆ rows V u ↔ ones s ⊆ rows V u := by
    simp only [Finset.subset_iff,ones,Finset.mem_filter,Finset.mem_univ,true_and]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j ∈ A
    · simp [hv u hj]
    rw [ht j hj]
  simp only [Available,he]

noncomputable def permitted (A : I → Cells) (V : L → Table) (choose : L → I)
    (i : I) (s : Ks) (l : L) : Bool :=
  decide (choose l = i ∧ Avoids k (A i) (V l) ∧ Available k (V l) s)

noncomputable def part (a : view → L) (A : I → Cells) (V : L → Table) (choose : L → I)
    (i : I) (s : Ks) : Fn := fun x ↦ permitted k A V choose i s (a x)

theorem exclusive (a : view → L) (A : I → Cells) (V : L → Table)
    (choose : L → I) (s : Ks) :
    DisjointAt (fun i ↦ part k a A V choose i s) := by
  intro x i j hi hj
  simp only [part,permitted,decide_eq_true_eq] at hi hj
  exact hi.1.symm.trans hj.1

theorem part_exterior (a : view → L) (A : I → Cells) (V : L → Table)
    (choose : L → I) (hp : ∀ l, Padded k (A (choose l)) (V l)) (i : I) :
    Exterior k (A i) (part k a A V choose i) := by
  intro s t ht
  funext x
  by_cases hi : choose (a x) = i
  · subst i
    simp only [part,permitted,available_iff k _ _ (hp (a x)) s t ht]
  simp [part,permitted,hi]

variable [Fintype L]

theorem partition (Z : Move) (s : Ks) (a : view → L) (f : Fn) (b : Bool) (P : L → Bool) :
    law k Z s (tap (pick f b (P ∘ a))) =
      ∑ l, if P l then law k Z s (tap (slice k f b a l)) else 0 := by
  simp only [conditional,Fixed.expand]
  rw [← Finset.sum_filter,Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_filter,Finset.sum_eq_single (a x)]
  · cases h : P (a x) <;> simp [pick,h,slice,Sketch.accept]
  · intro l _ hl
    simp [slice,pick,Ne.symm hl,Sketch.accept]
  · simp

theorem preserved (a : view → L) (A : I → Cells) (V : L → Table)
    (choose : L → I) (f : Fn) (hf : Follows k f a V) (i : I) :
    Preserved k (A i) (part k a A V choose i) f := by
  intro s b
  let P := permitted k A V choose i s
  change law k mark s (tap (pick f b (P ∘ a))) =
    law k (outside k (stop (A i))) s (tap (pick f b (P ∘ a)))
  rw [partition,partition]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split
  next h =>
    have hi := (of_decide_eq_true h : choose l = i ∧
      Avoids k (A i) (V l) ∧ Available k (V l) s)
    exact NativeInterior.equal k (stop (A i)) s _
      (NativeInterior.covers_of_avoids k _ _ hi.2.1 s hi.2.2 _ (follows_slice k f a V hf b l))
  rfl

end

/-! ## Charging failure only under uniform observations -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "D" => dimension (atRoot k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k

open NativeBlock (Price Apart Consistent shortfall)

local notation "Fn" => StoredParity.Circuit.View k → Bool

variable {I L : Type}
local notation "Table" => Entries (dimension k)

noncomputable def missed (a : view → L) (A : I → Cells) (V : L → Table)
    (choose : L → I) (x : view) := decide (¬ Avoids k (A (choose (a x))) (V (a x)))

variable [Fintype I]

theorem point (a : view → L) (A : I → Cells) (V : L → Table)
    (choose : L → I) (x : view) (s : Ks) :
    accept (pure (absent (fun i ↦ part k a A V choose i s) x)) ≤
      accept (pure (missed k a A V choose x)) + failure (V (a x)) s := by
  have h₀ : 0 ≤ failure (V (a x)) s := by
    refine Finset.sum_nonneg fun _ _ ↦ ?_
    unfold miss
    split <;> norm_num
  have h₁ (b : Bool) : accept (pure b) ≤ 1 := by cases b <;> simp [Sketch.accept]
  by_cases ha : Avoids k (A (choose (a x))) (V (a x))
  · by_cases hs : Available k (V (a x)) s
    · have he : absent (fun i ↦ part k a A V choose i s) x = false := by
        apply decide_eq_false
        intro h
        simpa [part,permitted,ha,hs] using h (choose (a x))
      rw [he]
      simp only [Sketch.accept,probOutput_pure]
      exact add_nonneg ENNReal.toReal_nonneg h₀
    exact (h₁ _).trans (le_add_of_nonneg_of_le ENNReal.toReal_nonneg
      (NativeInterior.unavailable k (V (a x)) s hs))
  have he : accept (pure (missed k a A V choose x)) = 1 := by
    simp [missed,ha,Sketch.accept]
  rw [he]
  exact (h₁ _).trans (le_add_of_nonneg_right h₀)

theorem exposure (a : view → L) (A : I → Cells) (V : L → Table)
    (choose : L → I) :
    uncovered idealView (part k a A V choose) ≤ mass idealView (missed k a A V choose) + loss k := by
  have hx (x : view) :
      (𝔼 s, accept (pure (absent (fun i ↦ part k a A V choose i s) x))) ≤
        accept (pure (missed k a A V choose x)) + loss k := by
    have h := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦ point k a A V choose x s
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at h
    exact h.trans (add_le_add le_rfl (failure_bound (V (a x))))
  simp only [uncovered,mass,Fixed.expand,Finset.expect_sum_comm,← Finset.mul_expect]
  conv_rhs => arg 2; rw [← one_mul (loss k),← Fixed.total idealView,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hx x) ENNReal.toReal_nonneg

variable [Fintype L]

theorem certify (a : view → L) (A : I → Cells) (V : L → Table)
    (choose : L → I) (f : Fn) (hf : Follows k f a V)
    (hp : ∀ l, Padded k (A (choose l)) (V l))
    {m r : ℕ} (hi : Fintype.card I ≤ m) (ha : ∀ i, D ≤ (A i).card)
    (hg : ∀ i s, Builds S {part k a A V choose i s} r) {η : ℝ}
    (he : mass idealView (missed k a A V choose) ≤ η) :
    Certified k f m r (η + loss k) := by
  refine ⟨I,inferInstance,hi,part k a A V choose,?_,exclusive k a A V choose,
    (exposure k a A V choose).trans (add_le_add he le_rfl)⟩
  intro i
  exact ⟨A i,ha i,part_exterior k a A V choose hp i,hg i,preserved k a A V choose f hf i⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeAdaptive
