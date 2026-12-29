import FormalProof4FHE.LWE.GSWOneCircularBlockLWEConditional

/-! # Security of the full hint at a fixed value when each entry reads at most one free bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UnaryHint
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
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (hint pad)
open SingleHint (Fits answer)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open IntervalCover.Circuit.Gates.Decode (queryPoly)

open SingleHint (hidden)

/-! ## One unknown bit in each auxiliary hint -/

section
variable (k : ℕ)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => Table k
local notation "g" => PairSyndrome.halfStep k

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (b : Bits v)
local notation "key" x:arg => Restriction.join e Bool (x,b)
local notation "Form" => Bits (aux k) → Bits (Nat.choose (aux k) 2)

def Unary (C : Form) := ∀ c : Col, ∃ (i : I) (f : Bool → Bool), ∀ x,
  C (key x) c = f ((key x) i)

def marks (C : Form) (s : Ks) (t : Rows) := pad k (C s) t

theorem cancel (C : Form) (s : Ks) (h : Rows) :
    marks k C s (marks k C s h) = h := (pad k (C s)).left_inv h

theorem reindex (C : Form) (s : Ks) (F : Rows → Rows → ℝ) :
    (𝔼 t, F t (marks k C s t)) = 𝔼 h, F (marks k C s h) h := by
  refine Fintype.expect_equiv (pad k (C s)) _ _ fun t ↦ ?_
  change F t (marks k C s t) = F (marks k C s (marks k C s t)) _
  rw [cancel]
  rfl

def constant (f : Bool → Bool) (r t : Bool) : R :=
  g * (if r ^^ f t then 1 else 0)

def matrix (p : Col → I) (F : Col → Bool → Bool) (h : Rows) : Tr :=
  (Matrix.of fun i c ↦ (Pi.single (p c)
      (constant k (F c) (h c) false - constant k (F c) (h c) true) : V) i,
    fun c ↦ constant k (F c) (h c) false)

theorem value (p : Col → I) (F : Col → Bool → Bool) (h : Rows) (s : Ks) (c : Col) :
    ProjectedTags.phase s (matrix k p F h) c = constant k (F c) (h c) (s (p c)) := by
  simp only [ProjectedTags.phase,matrix,Pi.sub_apply,vecMul,Matrix.of_apply,dotProduct_single]
  cases ht : s (p c) <;> simp [binaryEmbed,ht]

theorem translate {C : Form} (hg : Unary k e b C) (h : Rows) :
    ∃ U : Tr, ∀ x, ProjectedTags.phase (key x) U =
      ProjectedTags.phase (key x) (hidden k (marks k C (key x) h)) := by
  choose p F hf using hg
  refine ⟨matrix k p F h,fun x ↦ funext fun c ↦ ?_⟩
  rw [value]
  simp [ProjectedTags.phase,SingleHint.hidden,binaryEmbed,marks,PairSyndrome.pad,constant,hf]

end

/-! ## The conditional law with the complete hint string visible -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "ideal" => ($ᵗ Table k)
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (b : Bits v)
local notation "key" x:arg => Restriction.join e Bool (x,b)
local notation "bill" P:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) u (count k)
  (width (FreeSet.index k)) (Polynomial.eval k (queryPoly P)) (narrow (FreeSet.index k)) δ
local notation "Form" => Bits (aux k) → Bits (Nat.choose (aux k) 2)

noncomputable def view (C : Form) (D : Joint) :=
  𝔼 s, 𝔼 t, answer k s t (D (marks k C s t))

noncomputable def errorAt (C : Form) (D : Joint) (h : Rows) :=
  𝔼 x, |answer k (key x) (marks k C (key x) h) (D h) - score ideal (D h)|

theorem finite (P : Polynomial ℕ) {C : Form} (hg : Unary k e b C)
    {D : Joint} (hd : Fits k D (P.eval k)) (h : Rows)
    {δ : ℝ} (hc : bill (FirstMask.budget P) δ) :
    errorAt k e b C D h ≤ δ := by
  obtain ⟨U,hU⟩ := translate k e b hg h
  simp only [errorAt,SingleHint.formula,← hU]
  exact BlockLWE.finite k e b P (hd h) U hc

theorem at_hint (C : Form) (D : Joint) :
    view k C D = 𝔼 h, 𝔼 s, answer k s (marks k C s h) (D h) := by
  rw [view]
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun s _ ↦ reindex k C s (fun t h ↦ answer k s t (D h))

theorem bound {C : Form} {D : Joint} {δ : ℝ}
    (h : ∀ b h, errorAt k e b C D h ≤ δ) :
    |view k C D - SingleHint.uniform k D| ≤ δ := by
  rw [at_hint,SingleHint.uniform,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun r _ ↦ ?_)
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score ideal (D r)),
    ← Finset.expect_sub_distrib,BlockLWE.split e]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  exact (Finset.abs_expect_le _ _).trans (h b r)

theorem baseline (P : Polynomial ℕ) {C : Form} (hg : ∀ b, Unary k e b C)
    {D : Joint} (hd : Fits k D (P.eval k))
    {δ : ℝ} (hc : bill (FirstMask.budget P) δ) :
    |view k C D - SingleHint.uniform k D| ≤ δ :=
  bound k e fun b h ↦ finite k e b P (hg b) hd h hc

theorem close (P : Polynomial ℕ) {C : Form} (hg : ∀ b, Unary k e b C)
    {D : Joint} (hd : Fits k D (P.eval k))
    {δ : ℝ} (hc : bill (FirstMask.budget P) δ) :
    |SingleHint.loss k D - (|SingleHint.real k D - view k C D|)| ≤ δ := by
  unfold SingleHint.loss
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact baseline k e P hg hd hc

end

end FormalProof4FHE.LWE.GSWOneCircular.UnaryHint
