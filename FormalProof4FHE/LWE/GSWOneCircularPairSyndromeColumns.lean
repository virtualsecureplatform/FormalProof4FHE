import FormalProof4FHE.LWE.GSWOneCircularGroupOmissionSecurity

/-! # Exact column selection with a binary linear hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairSyndrome
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstMask (draw)
open Sketch (accept)
open TapePrivacy (maskMean)
open ProjectedTags (phase)
open ErrorHints (splice)

/-! ## Independent selection in a pair of batches -/

section
variable {k d n : ℕ}
local notation "Ks" => Bits d
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
variable (χ : ProbComp (ZMod (modulus k)))
local notation "errs" => ProbComp.sampleIID n χ

variable (T : Finset (Fin n))

def columns (A B : As) : As := Matrix.of fun i c ↦ if c ∈ T then B i c else A i c

def exchange (p : (As) × (As)) := (columns T p.1 p.2, columns T p.2 p.1)

theorem involution : Function.Involutive (exchange (k := k) (d := d) T) := by
  intro p
  apply Prod.ext <;> ext i j <;> by_cases h : j ∈ T <;> simp [exchange, columns, h]

theorem uniform (F : As → ℝ) :
    (𝔼 A, 𝔼 B, F (columns T A B)) = 𝔼 A, F A := by
  calc
    _ = 𝔼 p : (As) × (As), F (exchange T p).1 := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      rfl
    _ = 𝔼 p : (As) × (As), F p.1 :=
      Fintype.expect_equiv
        (show _ ≃ _ from ⟨exchange T,exchange T,involution T,involution T⟩) _ _ fun _ ↦ rfl
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp

def choose (X Y : Tr) : Tr := (columns T X.1 Y.1, splice T X.2 Y.2)

theorem choose_draw (s : Ks) (z z' f f' : Ys) (A B : As) :
    choose T (draw s (f+z) A) (draw s (f'+z') B) =
      draw s (splice T f f' + splice T z z') (columns T A B) := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  by_cases h : j ∈ T <;> simp [choose, splice, draw, vecMul, columns, h]

noncomputable def joint (s : Ks) (z z' : Ys) (F : (Tr) → (Tr) → ProbComp Bool) : ℝ :=
  expectation errs fun f ↦ expectation errs fun f' ↦
    𝔼 A, 𝔼 B, accept (F (draw s (f+z) A) (draw s (f'+z') B))

theorem selected (s : Ks) (z z' : Ys) (F : Test) :
    joint χ s z z' (fun X Y ↦ F (choose T X Y)) =
      expectation errs fun f ↦ maskMean s (f + splice T z z') F := by
  unfold joint
  simp only [choose_draw]
  have h (f f' : Ys) :
      (𝔼 A, 𝔼 B, accept (F (draw s (splice T f f' + splice T z z') (columns T A B)))) =
        maskMean s (splice T f f' + splice T z z') F :=
    uniform T fun A ↦ accept (F (draw s (splice T f f' + splice T z z') A))
  simp only [h]
  exact ErrorHints.independent χ T fun f ↦ maskMean s (f + splice T z z') F

end

/-! ## An affine pair of samples and a binary linear hint -/

section
variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Z" => IntervalOrdinary.correction k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3

def halfStep : R := 2^(b - 1)

theorem twice : halfStep k + halfStep k = (2:R)^b := by
  have hw : 0 < w := by unfold width scale; positivity
  rw [← two_mul, halfStep, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ b by omega)]

def cut (s : Ks) : Rows := fun c ↦ s (Half.pair c).1 ^^ s (Half.pair c).2

def pad (u : Rows) : (Rows) ≃ (Rows) where
  toFun t c := t c ^^ u c
  invFun t c := t c ^^ u c
  left_inv t := by funext c; simp
  right_inv t := by funext c; simp

def hint (s : Ks) (t : Rows) : Rows := pad k (cut k s) t

theorem fresh (s : Ks) (F : Rows → ℝ) :
    (𝔼 t, F (hint k s t)) = 𝔼 t, F t :=
  Fintype.expect_equiv (pad k (cut k s)) _ _ fun _ ↦ rfl

def positions (h : Rows) : Finset (Col) := Finset.univ.filter fun c ↦ h c

def other (t : Rows) : Rows := fun c ↦ !(t c)

def impulse (i : Fin (aux k)) : V := Pi.single (M := fun _ ↦ R) i (halfStep k)

/-- The public mask translation has one contribution from each endpoint. -/
def endpoints : As := Matrix.of fun i c ↦
  (impulse k (Half.pair c).1 + impulse k (Half.pair c).2 : V) i

def offset (t : Rows) : Tr := (endpoints k, halfStep k • binaryEmbed t)

def tag (s : Ks) (t : Rows) : Ys := phase s (offset k t)

theorem linear (s : Ks) (t : Rows) (c : Col) :
    tag k s t c = halfStep k * (binaryEmbed t c - binaryEmbed s (Half.pair c).1 -
      binaryEmbed s (Half.pair c).2) := by
  have hm : (fun i ↦ endpoints k i c) =
      (impulse k (Half.pair c).1 + impulse k (Half.pair c).2 : V) := rfl
  simp only [tag, ProjectedTags.phase, offset, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMul, hm, impulse,
    dotProduct_add, dotProduct_single]
  ring

theorem alternate (s : Ks) (t h : Rows) :
    splice (positions k h) (tag k s t) (tag k s (other k t)) = tag k s (pad k h t) := by
  funext c
  simp only [splice, positions, Finset.mem_filter, Finset.mem_univ, true_and, linear]
  cases hv : h c <;> simp [pad, other, binaryEmbed, hv]

theorem matches_key (s : Ks) (t : Rows) :
    splice (positions k (hint k s t)) (tag k s t) (tag k s (other k t)) = Z s := by
  have he : pad k (hint k s t) t = cut k s := by
    funext c
    change (t c ^^ (t c ^^ cut k s c)) = _
    simp
  rw [alternate, he]
  funext c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  rw [linear, IntervalOrdinary.entry, Half.pair_rank, ← twice]
  simp only [binaryEmbed, cut, Half.pair_rank]
  cases s i <;> cases s j <;> simp
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.PairSyndrome
