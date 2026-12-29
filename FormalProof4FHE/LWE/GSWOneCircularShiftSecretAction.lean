import FormalProof4FHE.LWE.GSWOneCircularUnaryHintSecurity

/-! # Changing an auxiliary binary secret without changing the phase -/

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
open FirstMask (draw)
open TapePrivacy (maskMean)
open ProjectedTags (phase)

open SignedError (act)
open SingleHint (uniform answer)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## A public change of the binary secret that leaves the phase fixed -/

section
variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)

def rows (r : Ks) (A : As) : As := Matrix.of fun i j ↦ act (r i) (A i j)

theorem twice (r : Ks) : Function.Involutive (rows (k := k) (n := n) r) := by
  intro A
  exact Matrix.ext fun i j ↦ SignedError.twice _ _

def perm (r : Ks) : Equiv.Perm (As) := ⟨rows r,rows r,twice r,twice r⟩

def move (r : Ks) (X : Tr) : Tr := (rows r X.1,X.2 - binaryEmbed r ᵥ* X.1)

theorem dot (r s : Ks) (A : As) :
    binaryEmbed (Parity.combine s r) ᵥ* rows r A = binaryEmbed s ᵥ* A - binaryEmbed r ᵥ* A := by
  funext j
  simp only [vecMul,dotProduct,Pi.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> cases hr : r i <;>
    simp [Parity.combine,binaryEmbed,rows,act,hs,hr]

theorem draw_eq (r s : Ks) (y : Ys) (A : As) :
    move r (draw s y A) = draw (Parity.combine s r) y (rows r A) := by
  simp only [move,FirstMask.draw,dot,sub_add_eq_add_sub]

theorem inverse (r : Ks) : Function.Involutive (move (k := k) (n := n) r) := by
  intro X
  have he : binaryEmbed r ᵥ* rows r X.1 = -(binaryEmbed r ᵥ* X.1) := by
    have ht : Parity.combine (fun _ ↦ false) r = r := by funext i; simp [Parity.combine]
    have hh := dot r (fun _ ↦ false) X.1
    rw [ht] at hh
    simpa [show (binaryEmbed (fun _ : Fin d ↦ false) : Fin d → R) = 0 by
      funext i; simp [binaryEmbed]] using hh
  simp [move,twice r X.1,he]

def change (r : Ks) : Equiv.Perm (Tr) := ⟨move r,move r,inverse r,inverse r⟩

theorem uniform (r : Ks) (F : Test) : score ideal (F ∘ move r) = score ideal F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (change r) _ _ fun _ ↦ rfl

theorem phase_shift (r s : Ks) (y : Ys) (F : Test) :
    maskMean s y (F ∘ move r) = maskMean (Parity.combine s r) y F := by
  simp only [maskMean,Function.comp_apply,draw_eq]
  exact Fintype.expect_equiv (perm r) _ _ fun _ ↦ rfl

end

/-! ## Cost of a public change of secret -/

section
variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Rows" => Bits n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "piece" => scaleCost (width k) + adder (width k)

theorem cost (r : Ks) : BatchSize S W (move r) ((d+1)*piece) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    change Has S W (fun X ↦ act (r i) (X.1 i j)) _
    rw [Nat.succ_mul]
    cases r i
    · exact (input.mask i j).budget (Nat.zero_le _)
    exact (negate hq (input.mask i j)).budget (by omega)
  intro j
  let f := fun (i : Fin d) (X : Tr) ↦ (binaryEmbed r i : R) * X.1 i j
  have hf : ∀ i, Has S W (f i) (scaleCost W) := fun i ↦
    (times hq (input.mask i j) _).budget (by unfold scaleCost; omega)
  have hs := sum hq f hf Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hs
  change Has S W (fun X ↦ X.2 j - (binaryEmbed r ᵥ* X.1) j) _
  simp only [sub_eq_add_neg]
  exact (plus hq (input.body j) (negate hq hs)).budget (by rw [Nat.succ_mul]; omega)

end

section
variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "S" => signals k

def gates (a z r : ℕ) := (a+1)*z*r*((a+1)*(scaleCost r+adder r))

noncomputable def budget (P : Polynomial ℕ) : Polynomial ℕ :=
  let size := Tangent.Clique.Direct.Flip.Original.size
  let x := (Polynomial.X + 1)^2
  let a := x * (4*x + 2)
  (size+1)*size^2*x*((size+1)*(x*(2*a)+a)) + P

theorem price (P : Polynomial ℕ) :
    gates d n w + P.eval k ≤ (budget P).eval k := by
  have he : (budget P).eval k = gates (dimension k) ((dimension k)^2) (width k) + P.eval k := by
    simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
    rfl
  rw [he]
  have hd := IntervalTriangle.room k
  have ht : n ≤ (dimension k)^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  have hw := (IntervalTriangle.widths k).2.2
  unfold gates scaleCost adder
  gcongr

theorem build (P : Polynomial ℕ) (r : Ks) {F : Test} (hf : Mixture S F (P.eval k)) :
    Mixture S (F ∘ move r) ((budget P).eval k) :=
  TableMoment.grow (NativeCoupled.compose _ (bundle (cost r)) hf) (price k P)

theorem shifted (r s : Ks) (t : Rows) (F : Test) :
    answer k s t (F ∘ move r) = answer k (Parity.combine s r) t F := by
  simp only [SingleHint.formula,SingleHint.hidden,ProjectedTags.phase,vecMul_zero,
    sub_zero,phase_shift]

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftSecret
