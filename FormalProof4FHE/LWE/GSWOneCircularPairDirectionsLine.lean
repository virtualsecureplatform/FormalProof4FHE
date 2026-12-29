import FormalProof4FHE.LWE.GSWOneCircularDisjointHitsSecurity

/-! # Translating the mask and response on the high levels of one product -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairDirections
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalDepth (observe)
open SparseSigns (high)
open DisjointHits (Fits Hit)
open NativeParity (offset)
open GroupGraph (cell)
open TriangleCenter (yes)

/-! ## A common direction for all high responses of one ordered pair -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "Tr" => HelperEntropy.Observation k
local notation "via" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "V" => Fin (dimension k) → ZMod (modulus k)

noncomputable def accept (D : offer) (X : Tr) := yes (via D X)

def line (a : V) (b : R) (u : Y) : Tr := (Matrix.of fun i j ↦ a i * u j,b • u)

theorem signal (a : V) (b : R) (u : Y) (s : Ks) :
    offset s (line k a b u) = (b - binaryEmbed s ⬝ᵥ a) • u := by
  funext j
  simp only [offset,line,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vecMul,dotProduct,
    Matrix.of_apply,sub_mul,Finset.sum_mul,mul_assoc]

theorem period {D : offer} {U : Tr} (h : Function.Periodic (accept k D) U) (s : Ks) :
    Function.Periodic (observe k µ D s) (offset s U) := by
  intro y
  have hz : offset s (((0,y) : Tr) + U) = y + offset s U := by
    simp only [offset,Prod.snd_add,Prod.fst_add,zero_add,add_sub_assoc]
  rw [← hz,IntervalDepth.observe,← NativeParity.offset_run,IntervalDepth.observe]
  unfold NativePublic.run score
  rw [PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext X
  rw [← add_assoc]
  exact h (X + (0,y))

theorem unit {D : offer} {a : V} {b : R} {u : Y} {s : Ks}
    (h : Function.Periodic (accept k D) (line k a b u))
    (hv : IsUnit (b - binaryEmbed s ⬝ᵥ a)) :
    Function.Periodic (observe k µ D s) u := by
  have hh := period k h s
  rw [signal] at hh
  have hp := hh.nsmul (Units.val (hv.unit⁻¹)).val
  rw [← Nat.cast_smul_eq_nsmul R,ZMod.natCast_zmod_val,smul_smul,hv.val_inv_mul,one_smul] at hp
  exact hp

theorem sum {α β γ : Type} [AddCommMonoid α] {f : α → β} {u : γ → α}
    (S : Finset γ) (h : ∀ j ∈ S, Function.Periodic f (u j)) :
    Function.Periodic f (∑ j ∈ S, u j) := by
  induction S using Finset.induction_on with
  | empty => intro x; simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add_period
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

end

/-! ## Joint periods for all product cells of a selected set -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "addAt" A:arg => -ActiveProducts.correction k A
local notation "I" => Fin (dimension k)
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Labels" => Fin (dimension k) × Fin (dimension k) → Finset (Fin (dimension k))

def edges (A : Rows) : Finset (pairs) := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2

def used (C : Labels) (A : Rows) := (edges k A).biUnion C

theorem mem {A : Rows} {i j : I} :
    (i,j) ∈ edges k A ↔ i ∈ A ∧ j ∈ A ∧ i ≠ j := by
  simp [edges,and_assoc]

theorem size (C : Labels) (A : Rows) {b : ℕ}
    (hc : ∀ p ∈ edges k A, (C p).card ≤ b) :
    (used k C A).card ≤ A.card^2*b := by
  have ht : (edges k A).card ≤ A.card^2 := by
    rw [sq,← Finset.card_product]
    exact Finset.card_filter_le _ _
  refine (Finset.card_biUnion_le).trans ((Finset.sum_le_sum hc).trans ?_)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right b ht

def Controls (D : offer) (E : Equiv.Perm (Ks)) (C : Labels) (p : pairs) :=
  ∀ s : Ks, Hit (C p) (E s) →
    Function.Periodic (observe k µ D s) (cell k p.1 p.2)

theorem together {D : offer} {E : Equiv.Perm (Ks)} {C : Labels} {A : Rows}
    (hc : ∀ p ∈ edges k A, Controls k D E C p) (s : Ks) (hs : Hit (used k C A) (E s)) :
    Function.Periodic (observe k µ D s) (addAt A) := by
  rw [← GroupGraph.sum k A]
  apply sum
  intro i hi
  apply sum
  intro j hj
  by_cases he : i = j
  · subst j
    rw [GroupGraph.diagonal]
    intro y
    rw [add_zero]
  have hp := (mem k).mpr ⟨hi,hj,he⟩
  refine hc (i,j) hp s ?_
  intro a ha
  exact hs a (Finset.mem_biUnion.mpr ⟨_,hp,ha⟩)

theorem equal {D : offer} {E : Equiv.Perm (Ks)} {C : Labels} {A : Rows}
    (hc : ∀ p ∈ edges k A, Controls k D E C p) (s : Ks) (hs : Hit (used k C A) (E s)) :
    DisjointHits.bias k D s = high k s (fun _ ↦ true) A 0 D := by
  rw [high,SparseSigns.positive,add_zero,together k hc s hs (sig s)]
  rfl

def Ready (D : offer) (E : Equiv.Perm (Ks)) (C : Labels) :=
  ∀ U : Rows, U.card ≤ K^2*L →
    ∃ (T : Finset Rows) (h : ℕ), T.Nonempty ∧ SparseSigns.Room k T h 1 ∧
      ∀ A ∈ T, Disjoint (used k C A) U ∧ (used k C A).card ≤ L ∧
        ∀ p ∈ edges k A, Controls k D E C p

theorem fits {D : offer} {E : Equiv.Perm (Ks)} {C : Labels} (h : Ready k D E C) :
    Fits k D E 0 := by
  intro U hu
  obtain ⟨T,t,ht,hr,hg⟩ := h U hu
  refine ⟨T,t,fun _ _ _ ↦ true,ht,hr,fun A ha ↦ ?_⟩
  obtain ⟨hd,hl,hc⟩ := hg A ha
  refine ⟨_,hd,hl,fun s hs ↦ ?_⟩
  rw [equal k hc s hs,add_zero]

end

end FormalProof4FHE.LWE.GSWOneCircular.PairDirections
