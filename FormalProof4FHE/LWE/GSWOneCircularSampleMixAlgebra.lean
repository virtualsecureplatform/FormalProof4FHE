import FormalProof4FHE.LWE.GSWOneCircularWideCenterBounds

/-! # Changing independent sample coefficients to cancel the quadratic signal -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SampleMix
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

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstMask (draw)
open TriangleCenter (yes)

/-! ## Adding a common noisy sample with independent coefficients -/

section

variable {k d : ℕ}
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "As" => Restriction.Masks (modulus k) d (Nat.choose d 2)
local notation "V" => Fin d → ZMod (modulus k)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr

def offset (m z : Ys) (f : R) : Ys := fun j ↦ m j * f + z j

def addition (m z : Ys) (a : V) (y : R) : Tr :=
  (Matrix.of fun i j ↦ m j * a i,offset m z y)

theorem phase (s : Ks) (m z : Ys) (a : V) (f : R) :
    ProjectedTags.phase s (addition m z a (binaryEmbed s ⬝ᵥ a + f)) = offset m z f := by
  funext j
  simp only [ProjectedTags.phase,addition,offset,Pi.sub_apply,vecMul,dotProduct,Matrix.of_apply]
  rw [mul_add,Finset.mul_sum]
  have he (i : Fin d) : m j * (binaryEmbed s i * a i) = binaryEmbed s i * (m j * a i) := by ring
  simp only [he]
  ring

def fixed (s : Ks) (e : Ys) : ProbComp Tr := draw s e <$> ($ᵗ As)

theorem translate (s : Ks) (e m z : Ys) (a : V) (f : R) (F : Test) :
    score (fixed s e) (fun X ↦ F (X + addition m z a (binaryEmbed s ⬝ᵥ a + f))) =
    score (fixed s (e + offset m z f)) F := by
  simp only [fixed,score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv
    (Equiv.addRight (addition m z a (binaryEmbed s ⬝ᵥ a + f)).1) _ _ fun A ↦ ?_
  rw [TriangleShuffle.translate,phase]
  rfl

theorem distance (e m z : Ys) (f : R) (B S : ℕ)
    (he : ∀ j, (mag (e j)).natAbs ≤ B) (hf : (mag f).natAbs ≤ B)
    (hm : ∀ j, (mag (m j)).natAbs ≤ S) (hz : ∀ j, (mag (z j)).natAbs ≤ S) (j : Fin n) :
    (mag ((e + offset m z f) j)).natAbs ≤ B + S * B + S := by
  rw [Pi.add_apply,offset,add_assoc]
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (he j)
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
      ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (hm j) hf)) (hz j))))

noncomputable def marker (s : Ks) (c : Fin n) : R :=
  if ∃ i j : Fin d, ∃ h : i < j, Triangle.rank i j h = c ∧ s i = true ∧ s j = true
    then 1 else 0

noncomputable def adjust (s : Ks) (f : R) : Ys := fun j ↦ marker s j * f

theorem small (s : Ks) (j : Fin n) : (mag (marker (k := k) s j)).natAbs ≤ 1 := by
  unfold marker
  split
  · simpa using centeredRepr_natCast_natAbs_le («q» := q) 1
  · simpa only [Nat.cast_zero] using (centeredRepr_natCast_natAbs_le («q» := q) 0).trans
      (by decide : 0 ≤ 1)

theorem control (s : Ks) (f : R) (j : Fin n) :
    (mag (adjust s f j)).natAbs ≤ (mag f).natAbs := by
  apply (centeredRepr_mul_natAbs_le _ _).trans
  simpa only [one_mul] using Nat.mul_le_mul_right (mag f).natAbs (small (k := k) s j)

/-- The public shift in one response cancels the entire tagged vector
under a translation of two independently sampled coefficient vectors. -/
theorem remove (b : ℕ) (s : Ks) (e m z : Ys) (f : R) :
    e + Triangle.signal b s + offset (marker s + m) z (f + 2^b) =
      e + offset m (adjust s f + z) (f + 2^b) := by
  funext j
  simp only [Pi.add_apply,Triangle.signal,offset,adjust,marker]
  split <;> ring

end

/-! ## Two changes of variables remove all product terms in the shifted experiment -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr

variable (S t : ℕ)

def coins (k d : ℕ) (S t : ℕ) :=
  ProbComp.sampleIID (Nat.choose d 2) (UniformInterval.sample (modulus k) S t)

theorem shifted (x : Ys) (B : ℕ) (hx : ∀ j, (mag (x j)).natAbs ≤ B) (F : Ys → ProbComp Bool) :
    |yes (coins k d S t >>= fun m ↦ F (x+m)) - yes (coins k d S t >>= F)| ≤
      Reduction.loss n S t B := by
  have h := Affine.Lossy.flood S t B 0 x hx F
  simp only [zero_add] at h
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans h

theorem joint (x y : Ys) (B C : ℕ) (hx : ∀ j, (mag (x j)).natAbs ≤ B)
    (hy : ∀ j, (mag (y j)).natAbs ≤ C)
    (F G : Ys → Ys → ProbComp Bool) (he : ∀ m z, F (x+m) z = G m (y+z)) :
    |yes (coins k d S t >>= fun m ↦ coins k d S t >>= F m) -
      yes (coins k d S t >>= fun m ↦ coins k d S t >>= G m)| ≤
      Reduction.loss n S t B + Reduction.loss n S t C := by
  let μ := coins k d S t
  have hm := shifted S t x B hx (fun m ↦ μ >>= F m)
  have hz := shifted S t y C hy (fun z ↦ μ >>= fun m ↦ G m z)
  have h (m : Ys) : F (x+m) = fun z ↦ G m (y+z) := funext (he m)
  simp only [h] at hm
  rw [abs_sub_comm] at hm
  rw [yes,yes,probOutput_bind_bind_swap] at hz
  conv at hz => lhs; arg 1; rhs; arg 1; rw [probOutput_bind_bind_swap]
  exact (abs_sub_le _ _ _).trans (add_le_add hm hz)

def experiment (s : Ks) (e : Ys) (f : R) (F : Test) : ProbComp Bool := do
  let m ← coins k d S t
  let z ← coins k d S t
  fixed s (e + offset m z f) >>= F

theorem erased (b : ℕ) (s : Ks) (e : Ys) (f : R) (B : ℕ) (hf : (mag f).natAbs ≤ B)
    (F : Test) :
    |yes (experiment S t s (e + Triangle.signal b s) (f + 2^b) F) -
      yes (experiment S t s e (f + 2^b) F)| ≤
      Reduction.loss n S t 1 + Reduction.loss n S t B := by
  refine joint S t (marker s) (adjust s f) 1 B (small s)
    (fun j ↦ (control s f j).trans hf)
    (fun m z ↦ fixed s (e + Triangle.signal b s + offset m z (f + 2^b)) >>= F)
    (fun m z ↦ fixed s (e + offset m z (f + 2^b)) >>= F) ?_
  intro m z
  rw [remove]

end

end FormalProof4FHE.LWE.GSWOneCircular.SampleMix
