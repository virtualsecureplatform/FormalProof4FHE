import FormalProof4FHE.LWE.GSWOneCircularShiftSecretAction

/-! # Conditional security after independent changes to the genuine hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShiftSecret
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (hint cut)
open SingleHint (uniform answer)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open IntervalCover.Circuit.Gates.Decode (queryPoly)

open FixedBlock (remaining)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open UnaryHint (marks Unary)

/-! ## A hint shift independent of every bit in the secret -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "S" => signals k
local notation "ideal" => ($ᵗ Table k)

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (b : Bits v)
local notation "key" x:arg => Restriction.join e Bool (x,b)
local notation "bill" P:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) u (count k)
  (width (FreeSet.index k)) (Polynomial.eval k (queryPoly P)) (narrow (FreeSet.index k)) δ
local notation "Form" => Bits (aux k) → Bits (Nat.choose (aux k) 2)

def shift (C : Form) (x : Ks) (z : Rows) := marks k C x (hint k x z)

noncomputable def deviation (z : Rows) (F : Test) :=
  𝔼 s, |answer k s (hint k s z) F - score ideal F|

theorem replace (C : Form) (x r : Ks) (z : Rows) :
    hint k (Parity.combine x r) (shift k C x z) = marks k C x (hint k r z) := by
  rw [← VertexHint.combine]
  have he : hint k x (shift k C x z) = marks k C x z := by
    funext c
    change (z c ^^ cut k x c ^^ C x c ^^ cut k x c) = (z c ^^ C x c)
    rw [Bool.xor_right_comm]
    simp
  rw [he]
  funext c
  change (z c ^^ C x c ^^ cut k r c) = (z c ^^ cut k r c ^^ C x c)
  exact Bool.xor_right_comm _ _ _

theorem average_shift (C : Form) (x : Ks) (z : Rows) (F : Test) :
    deviation k (shift k C x z) F = 𝔼 r,
      |answer k x (marks k C x (hint k r z)) (F ∘ move r) - score ideal (F ∘ move r)| := by
  symm
  refine Fintype.expect_equiv (Parity.flipBy x) _ _ fun r ↦ ?_
  rw [shifted,uniform]
  change _ = |answer k (Parity.combine x r) (hint k (Parity.combine x r) _) F - _|
  rw [replace]

theorem profile (C : Form) (z : Rows) (F : Test) :
    (𝔼 x, deviation k (shift k C (key x) z) F) =
      𝔼 r, UnaryHint.errorAt k e b C (fun _ ↦ F ∘ move r) (hint k r z) := by
  simp only [average_shift,UnaryHint.errorAt]
  rw [Finset.expect_comm]

theorem finite (P : Polynomial ℕ) {C : Form} (hg : Unary k e b C)
    {F : Test} (hf : Mixture S F (P.eval k)) (z : Rows)
    {δ : ℝ} (hc : bill (FirstMask.budget (budget P)) δ) :
    (𝔼 x, deviation k (shift k C (key x) z) F) ≤ δ := by
  rw [profile]
  exact Finset.expect_le Finset.univ_nonempty fun r _ ↦ UnaryHint.finite k e b (budget P)
    (D := fun _ ↦ F ∘ move r) hg (fun _ ↦ build k P r hf) _ hc

end

/-! ## Independent vertex coins with an arbitrary endpoint selected at each internal pair -/

section
variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "S" => signals k

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (b : Bits v)
local notation "bill" P:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) u (count k)
  (width (FreeSet.index k)) (Polynomial.eval k (queryPoly P)) (narrow (FreeSet.index k)) δ
local notation "Form" => Bits (aux k) → Bits (Nat.choose (aux k) 2)

open UnaryHint (outside constant_outside)

def coin (a : Rows) (x : Ks) (c : Col) : Bool :=
  if a c then x (Half.pair c).1 else x (Half.pair c).2

noncomputable def stars (U : Finset I) (a : Rows) (x : Ks) (z : Rows) : Rows := fun c ↦
  if c ∈ remaining U then z c ^^ coin k a x c else z c

noncomputable def retained (U : Finset I) (a : Rows) : Form := fun x c ↦
  if c ∈ remaining U then coin k (fun j ↦ !(a j)) x c else cut k x c

theorem orientation (a : Rows) : Unary k e b (retained k (outside k e) a) := by
  intro c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  simp only [retained,coin,cut,Half.pair_rank,FixedBlock.stays]
  by_cases hi : i ∈ outside k e
  · obtain ⟨r,hr⟩ := constant_outside k e b hi
    exact ⟨j,fun z ↦ r ^^ z,fun x ↦ by simp [hi,hr x]⟩
  by_cases hj : j ∈ outside k e
  · obtain ⟨r,hr⟩ := constant_outside k e b hj
    exact ⟨i,fun z ↦ z ^^ r,fun x ↦ by simp [hj,hr x]⟩
  cases he : a (Triangle.rank i j h)
  · exact ⟨i,id,fun x ↦ by simp [hi,hj]⟩
  exact ⟨j,id,fun x ↦ by simp [hi,hj]⟩

theorem restore (U : Finset I) (a : Rows) (x : Ks) (z : Rows) :
    stars k U a x z = shift k (retained k U a) x z := by
  funext c
  change _ = (z c ^^ cut k x c ^^ retained k U a x c)
  by_cases hh : c ∈ remaining U
  · cases ha : a c
    · simp only [stars,retained,coin,ite_eq_left hh,ha,cut,Bool.not_false,ite_true,Bool.false_eq_true,
        ite_false]
      cases x (Half.pair c).1 <;> cases x (Half.pair c).2 <;> simp
    simp [stars,retained,coin,hh,ha,cut]
  simp [stars,retained,hh]

theorem directed (P : Polynomial ℕ) (a z : Rows)
    {F : Test} (hf : Mixture S F (P.eval k))
    {δ : ℝ} (hc : bill (FirstMask.budget (budget P)) δ) :
    (𝔼 x, deviation k (stars k (outside k e) a x z) F) ≤ δ := by
  simp only [restore]
  rw [BlockLWE.split e]
  exact Finset.expect_le Finset.univ_nonempty fun t _ ↦
    finite k e t P (orientation k e t a) hf z hc

end

/-! ## Uniform bounds over shifts chosen independently of the key -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "two" => OuterLWE.Secure FreeSet.index FixedBlock.left
local notation "Frame" i:arg v:arg => Fin (FixedBlock.left i) ⊕ Fin v ≃ Fin (aux i)
local notation "Form" i:arg => Bits (aux i) → Bits (Nat.choose (aux i) 2)
local notation "Test" i:arg => Table i → ProbComp Bool

theorem secure (D : ℕ → ℕ) (hl : OuterLWE.Secure FreeSet.index D) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Fin (D i) ⊕ Fin v ≃ Fin (aux i)) (b : Bits v) (C : Form i),
        Unary i e b C → ∀ F : Test i, Mixture (signals i) F (P.eval i) →
        ∀ z, (𝔼 x, deviation i (shift i C (Restriction.join e Bool (x,b)) z) F) ≤ δ i := by
  obtain ⟨δ,_,hn,hc⟩ := OuterLWE.uniform_cost FreeSet.index D hl
    (queryPoly (FirstMask.budget (budget P)))
  exact ⟨δ,hn,fun i _ e b _ hg _ hf z ↦ finite i e b P hg hf z (hc i)⟩

theorem spread (D : ℕ → ℕ) (hl : OuterLWE.Secure FreeSet.index D) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Fin (D i) ⊕ Fin v ≃ Fin (aux i)) a z,
      ∀ F : Test i, Mixture (signals i) F (P.eval i) →
        (𝔼 x, deviation i (stars i (UnaryHint.outside i e) a x z) F) ≤ δ i := by
  obtain ⟨δ,_,hn,hc⟩ := OuterLWE.uniform_cost FreeSet.index D hl
    (queryPoly (FirstMask.budget (budget P)))
  exact ⟨δ,hn,fun i _ e a z _ hf ↦ directed i e P a z hf (hc i)⟩

theorem full_block (hl : regular) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i a z, ∀ F : Test i, Mixture (signals i) F (P.eval i) →
        (𝔼 x, deviation i (stars i ∅ a x z) F) ≤ δ i := by
  obtain ⟨δ,hn,hc⟩ := spread aux hl P
  refine ⟨δ,hn,fun i a z F hf ↦ ?_⟩
  let e := BlockLWE.coords (le_refl (aux i))
  have he : UnaryHint.outside i e = ∅ := Finset.card_eq_zero.mp
    ((UnaryHint.count_outside i e).trans (Nat.sub_self _))
  rw [← he]
  exact hc i _ e a z F hf

theorem small_block (hl : two) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Frame i v) a z,
      ∀ F : Test i, Mixture (signals i) F (P.eval i) →
        (𝔼 x, deviation i (stars i (UnaryHint.outside i e) a x z) F) ≤ δ i :=
  spread FixedBlock.left hl P

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftSecret
