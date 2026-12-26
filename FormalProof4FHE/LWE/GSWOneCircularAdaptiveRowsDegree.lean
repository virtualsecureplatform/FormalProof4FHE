import FormalProof4FHE.LWE.GSWOneCircularAdaptiveRowsAlign

/-! # Low degree from adaptive access to the order of mask rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveRows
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

open OrderRank (label level pin anchor rows)
open NativeSpan (LocalOn LocalSum Radius nearSet near_budget)
open NativeAux (combined)

/-! ## Adaptive queries for a row or for its position -/

section

variable {n m q r : ℕ}
local notation "Idx" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "PermVal" => Equiv.Perm (Fin n) → ℝ

/-- Finite real sums of functions on the positions of at most r rows.
The inspected set can differ between summands. -/
inductive Span (r : ℕ) : (Equiv.Perm (Fin n) → ℝ) → Prop where
  | term (T : Finset (Fin n)) (ht : T.card ≤ r) (F) (hf : Sources T F) : Span r F
  | zero : Span r (fun _ ↦ 0)
  | add (F G) (hf : Span r F) (hg : Span r G) : Span r (fun σ ↦ F σ + G σ)

theorem total {I : Type} [Fintype I] (F : I → PermVal) (h : ∀ i, Span r (F i)) :
    Span r (fun σ ↦ ∑ i, F i σ) := by
  suffices ∀ T : Finset I, Span r (fun σ ↦ ∑ i ∈ T, F i σ) from this _
  intro T
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add _ _ (h i) ih

theorem restrict {F : PermVal} (hf : Span r F) (i j : Idx) :
    Span (r+1) (fun σ ↦ if σ.symm i = j then F σ else 0) := by
  induction hf with
  | term T ht F he =>
    refine .term (insert i T) ((Finset.card_insert_le _ _).trans (by omega)) _ ?_
    intro π τ h
    simp only [h i (Finset.mem_insert_self _ _),he π τ (fun a ha ↦ h a (Finset.mem_insert_of_mem ha))]
  | zero => simp only [ite_self]; exact .zero
  | add F G _ _ ih jh =>
    have he (b : Prop) [Decidable b] (u v : ℝ) :
        (if b then u+v else 0) = (if b then u else 0) + (if b then v else 0) := by
      split <;> simp
    simp only [he]
    exact .add _ _ ih jh

/-- A query asks for the source at a position or the position of a
specified source. Real leaf values and finite sums are allowed. -/
inductive Reads : ℕ → (Equiv.Perm (Fin n) → ℝ) → Prop where
  | stop (r : ℕ) (c : ℝ) : Reads r (fun _ ↦ c)
  | add {r : ℕ} {F G} (hf : Reads r F) (hg : Reads r G) : Reads r (fun σ ↦ F σ + G σ)
  | source {r : ℕ} (i : Fin n) (F : Fin n → Equiv.Perm (Fin n) → ℝ)
      (h : ∀ a, Reads r (F a)) : Reads (r+1) (fun σ ↦ F (σ i) σ)
  | position {r : ℕ} (a : Fin n) (F : Fin n → Equiv.Perm (Fin n) → ℝ)
      (h : ∀ i, Reads r (F i)) : Reads (r+1) (fun σ ↦ F (σ.symm a) σ)

theorem expanded {F : PermVal} (h : Reads r F) : Span r F := by
  induction h with
  | stop r c => exact .term ∅ (by simp) _ (fun _ _ _ ↦ rfl)
  | add _ _ ih jh => exact .add _ _ ih jh
  | source i F _ ih =>
    simpa only [Equiv.symm_apply_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using
      total _ (fun a ↦ restrict (ih a) a i)
  | position a F _ ih =>
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] using
      total _ (fun i ↦ restrict (ih i) a i)

end

/-! ## Low degree of the symmetrized responses on a Hamming level -/

section

variable {n m q r : ℕ}
local notation "Idx" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "K" => Bits n
local notation "PermVal" => Equiv.Perm (Fin n) → ℝ
local notation "Point" => Finset (Fin n)

theorem extend_local (T : Point) (z : K → K) (f : K → ℝ)
    (h : ∀ x y, (∀ i ∈ T, z x i = z y i) → f x = f y) :
    ∃ g, LocalOn T g ∧ ∀ x, g (z x) = f x := by
  let entry := fun x : K ↦ fun i : T ↦ x i.val
  let lift := Function.invFun (entry ∘ z)
  refine ⟨fun t ↦ f (lift (entry t)),fun x y he ↦ ?_,fun x ↦ ?_⟩
  · have ha : entry x = entry y := funext fun i ↦ he i.val i.property
    simp only [ha]
  apply h
  intro i hi
  have he : entry (z (lift (entry (z x)))) = entry (z x) :=
    Function.invFun_eq (f := entry ∘ z) ⟨x,rfl⟩
  exact congrFun he ⟨i,hi⟩

theorem low (s : K) (p : Idx) (π : K → Perm) (z : K → K)
    (hp : ∀ x, π x p = p) (ha : ∀ x i, z x (π x i) = s i)
    (hw : ∀ x, level (z x) = level s)
    (F : PermVal) (h : Span r F) :
    ∃ g, LocalSum {Parity.emptyBits} r g ∧ ∀ x, g (z x) = sym s p F (π x) := by
  induction h with
  | term T ht F hf =>
    have he (x y : K) (hxy : ∀ i ∈ T, z x i = z y i) :
        sym s p F (π x) = sym s p F (π y) :=
      constant_on s (z x) (z y) p _ _ (ha x) (ha y) (hp x) (hp y) T hxy
        ((hw x).trans (hw y).symm) F hf
    obtain ⟨g,hg,he'⟩ := extend_local T z _ he
    refine ⟨g,?_,he'⟩
    simpa [Parity.walsh,Parity.emptyBits,Parity.bitSign] using
      LocalSum.term (Z := {Parity.emptyBits}) Parity.emptyBits (Finset.mem_singleton_self _)
        T ht g hg
  | zero => exact ⟨fun _ ↦ 0,.zero,by simp [sym]⟩
  | add F G _ _ ih jh =>
    obtain ⟨a,ha,hea⟩ := ih
    obtain ⟨b,hb,heb⟩ := jh
    refine ⟨fun x ↦ a x + b x,.add _ _ ha hb,?_⟩
    intro x
    simp only [hea,heb,sym,Finset.expect_add_distrib]

theorem table_rank {X : Type} [Fintype X] (s : K) (p : Idx) (π : K → Perm) (z : K → K)
    (hp : ∀ x, π x p = p) (ha : ∀ x i, z x (π x i) = s i)
    (hw : ∀ x, level (z x) = level s)
    (F : X → PermVal) (h : ∀ a, Span r (F a)) :
    (Matrix.of fun a x ↦ sym s p (F a) (π x)).rank ≤
      (nearSet ({Parity.emptyBits} : Finset (Bits n)) r).card := by
  choose g hg he using fun a ↦ low s p π z hp ha hw (F a) (h a)
  let A := Matrix.of g
  have heq : (Matrix.of fun a x ↦ sym s p (F a) (π x)) = A.submatrix id z := by
    refine Matrix.ext fun a x ↦ (he a x).symm
  rw [heq]
  exact (Matrix.rank_submatrix_le A id z).trans
    (OrientationRank.fourier_rank _ _ (fun a ↦ NativeSpan.local_spectrum (hg a)))

end

/-! ## The averaged table at each response vector and public mask -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "Pos" => Fin (dimension k)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
local notation "Plan" => Bits (dimension k) → Fin (count k) → Equiv.Perm (Fin (dimension k))
local notation "quota" => NativeHints.budget k
local notation "limit" => NativeHints.reserve k + k + 2
local notation "responses" D:arg v:arg B:arg => OrderRank.orbit k D v B

noncomputable local instance orders (s : Ks) (p : Pos) :
    SampleableType (Stable s p) := SampleableType.ofFintype _

noncomputable def route (s : Ks) (p : Pos) (π : Ks → Perm) (a : Stable s p) : Plan :=
  fun x _ ↦ a.val.trans (π x)

theorem sym_rank (s : Ks) (p : Pos) (π : Ks → Perm) (z : Ks → Ks)
    (hp : ∀ x, π x p = p) (ha : ∀ x i, z x (π x i) = s i)
    (hw : ∀ x, level (z x) = level s)
    (D : offer) (v : Body) (B : Mask)
    (h : ∀ A, Span r ((responses D v B) A)) (hr : Radius N limit r) :
    (OrderRank.average k ($ᵗ (Stable s p)) D v B (route k s p π)).rank ≤ quota := by
  have he : OrderRank.average k ($ᵗ (Stable s p)) D v B (route k s p π) =
      Matrix.of fun A x ↦ sym s p ((responses D v B) A) (π x) := by
    refine Matrix.ext fun A x ↦ ?_
    simp only [OrderRank.average,Matrix.of_apply,sym,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    rfl
  rw [he]
  refine (table_rank s p π z hp ha hw (responses D v B) h).trans ?_
  have hb := near_budget k {Parity.emptyBits} k r
    (by rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (by decide)) hr
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hb

theorem admits (s : Ks) (D : offer) (v : Body)
    (h : ∀ B A, Span r ((responses D v B) A)) (hr : Radius N limit r) :
    OrderRank.Admits k D v s := by
  intro B
  let p := anchor k s
  obtain ⟨π,hp,hm⟩ := OrderRank.simultaneous k s
  let z := fun x ↦ if label k s = label k x then x else s
  have hz (x) : label k s = label k (z x) := by unfold z; split <;> simp [*]
  let ρ := π ∘ z
  refine ⟨Stable s p,inferInstance,$ᵗ (Stable s p),route k s p ρ,?_,?_,?_⟩
  · intro a x j
    exact (congrArg (ρ x) a.property.1).trans (hp _)
  · intro a x hx j i
    have he : z x = x := ite_eq_left hx
    change x (π (z x) (a.val i)) = s i
    rw [he,hm x hx,a.property.2]
  exact sym_rank k s p ρ z (fun _ ↦ hp _) (fun x ↦ hm _ (hz x))
    (fun x ↦ (Prod.mk.inj (hz x)).1.symm) D v B (h B) hr

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveRows
