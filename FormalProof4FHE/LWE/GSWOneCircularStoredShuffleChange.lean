import FormalProof4FHE.LWE.GSWOneCircularOverlapRankSecurity

/-! # Public changes of secret before fresh errors are sampled -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredShuffle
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
open FirstMask (draw)
open ShiftSecret (move)
open SignedError (turn act signs)
open GSWBinaryRandomization (Monomial monomialValue)
open Parity (combine)
open FirstParity (given)

/-! ## An exact secret permutation for an arbitrary table of monomial signals -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "V" => Fin d → ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)

def flag (r : Ks) (m : Monomial d) : Bool :=
  match m with
  | .zero => false
  | .linear i => r i
  | .quadratic i j => r i ^^ r j

def column (r : Ks) (w : R) (m : Monomial d) : V :=
  match m with
  | .quadratic i j =>
    Pi.single i (-w * binaryEmbed r j) + Pi.single j (-w * binaryEmbed r i)
  | _ => 0

def body (r : Ks) (w : R) (m : Monomial d) : R :=
  match m with
  | .zero => 0
  | .linear i => w * binaryEmbed r i
  | .quadratic i j => -w * binaryEmbed r i * binaryEmbed r j

theorem entry (s r : Ks) (w : R) (m : Monomial d) :
    act (flag r m) (w * monomialValue m (binaryEmbed s)) +
        (body r w m - binaryEmbed (combine s r) ⬝ᵥ column r w m) =
      w * monomialValue m (binaryEmbed (combine s r)) := by
  cases m with
  | zero => simp [flag,act,monomialValue,body,column]
  | linear i =>
    cases hr : r i <;> cases hs : s i <;>
      simp [flag,act,monomialValue,body,column,binaryEmbed,combine,hr,hs]
  | quadratic i j =>
    simp only [flag,body,monomialValue,column,dotProduct_add,dotProduct_single]
    cases hr : r i <;> cases ht : r j <;> cases hs : s i <;> cases hv : s j <;>
      simp [act,binaryEmbed,combine,hr,ht,hs,hv]

variable (m : Fin n → Monomial d) (z : Fin n → ZMod (modulus k))

def tag (s : Ks) := GSWBinaryRandomization.signal m z (binaryEmbed s)

def correction (r : Ks) : Tr :=
  (Matrix.of fun i c ↦ column r (z c) (m c) i, fun c ↦ body r (z c) (m c))

theorem phase (s r : Ks) :
    signs (flag r ∘ m) (tag m z s) + ProjectedTags.phase (combine s r) (correction m z r) =
      tag m z (combine s r) :=
  funext fun c ↦ entry s r (z c) (m c)

def change (r : Ks) : Equiv.Perm Tr :=
  (ShiftSecret.change r).trans (turn (flag r ∘ m) (correction m z r))

theorem transform (r s : Ks) (F : Test) :
    TapePrivacy.maskMean s (tag m z s) (F ∘ change m z r) =
      TapePrivacy.maskMean (combine s r) (tag m z (combine s r)) F := by
  change TapePrivacy.maskMean _ _ ((F ∘ turn (flag r ∘ m) (correction m z r)) ∘ move r) = _
  rw [ShiftSecret.phase_shift,SignedError.shift,phase]

theorem uniform (r : Ks) (F : Test) :
    score ideal (F ∘ change m z r) = score ideal F := by
  change score _ ((F ∘ turn (flag r ∘ m) (correction m z r)) ∘ move r) = _
  rw [ShiftSecret.uniform,SignedError.uniform]

end

/-! ## Adding the actual noise only after changing the secret -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)

open Tangent.Clique.Direct.Square (mix_score)
open TapePrivacy (maskMean)

def smooth (χ : ProbComp R) (F : Test) (X : Tr) :=
  ProbComp.sampleIID n χ >>= fun e ↦ F (X + (0,e))

theorem exact_mask (Z : Tag) (s : Ks) (F : Test) :
    score (given (pure 0) Z s) F = maskMean s (Z s) F := by
  have he : ProbComp.sampleIID n (pure (0 : R)) = pure (0 : Ys) := Fin.mOfFn_pure n _
  simp only [TableParity.fixed_score,he,expectation_pure,zero_add,maskMean]

theorem match_noise (χ : ProbComp R) (Z : Tag) (s : Ks) (F : Test) :
    maskMean s (Z s) (smooth χ F) = score (given χ Z s) F := by
  rw [TableParity.fixed_score]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  simp only [smooth,Sketch.accept,PartialSearch.event]
  refine congrArg (expectation _) ?_
  funext e
  simp only [Prod.mk_add_mk,draw,add_zero,add_assoc,add_comm (Z s) e]

theorem smoothed (χ : ProbComp R) (F : Test) :
    score ideal (smooth χ F) = score ideal F := by
  rw [TableParity.uniform,TableParity.uniform]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  conv_rhs => rw [← expectation_const (ProbComp.sampleIID n χ) (𝔼 y, Sketch.accept (F (A,y)))]
  simp only [smooth,Sketch.accept,PartialSearch.event,expectation,Finset.expect_sum_comm,
    ← Finset.mul_expect,Prod.mk_add_mk,add_zero]
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (_ * ·) ?_
  exact Fintype.expect_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl

variable (m : Fin n → Monomial d) (z : Fin n → ZMod (modulus k))

def mix (χ : ProbComp R) (F : Test) : Test :=
  Color.mix fun r ↦ smooth χ F ∘ change m z r

theorem shuffled (χ : ProbComp R) (s : Ks) (F : Test) :
    score (given (pure 0) (tag m z) s) (mix m z χ F) =
      𝔼 t, score (given χ (tag m z) t) F := by
  rw [mix,mix_score]
  refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun r ↦ ?_
  rw [exact_mask,transform,match_noise]
  rfl

theorem ideal_mix (χ : ProbComp R) (F : Test) :
    score ideal (mix m z χ F) = score ideal F := by
  simp only [mix,mix_score,uniform,smoothed,Finset.expect_const Finset.univ_nonempty]

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredShuffle
