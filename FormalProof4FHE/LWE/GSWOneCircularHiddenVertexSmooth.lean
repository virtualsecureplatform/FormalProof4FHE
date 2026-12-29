import FormalProof4FHE.LWE.GSWOneCircularFlipAverageSampler

/-! # One random flip in a single table with binary linear hints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenVertex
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

open PairSyndrome (hint)
open VertexHint (step flip)
open SingleHint (Fits answer)

/-! ## Randomizing a single-table reader before the challenge -/

section
variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Ks" => Bits (aux k)
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool
local notation "origin" => (fun _ : Fin (aux k) ↦ false)
local notation "W" => FlipAverage.cost (aux k) (aux k)
local notation "R₀" => FlipAverage.sampler (aux k)

def rotate (x : Ks) (D : Joint) : Joint := fun h ↦ D (hint k x h)

noncomputable def smooth (D : Joint) : Joint :=
  fun h X ↦ R₀ >>= fun x ↦ rotate k x D h X

theorem rotated (x : Ks) {a : ℕ} {D : Joint} (hf : Fits k D a) :
    Fits k (rotate k x D) a := fun _ ↦ hf _

theorem fitted {a : ℕ} {D : Joint} (hf : Fits k D a) :
    Fits k (smooth k D) a :=
  fun h ↦ JointCompression.mixture R₀ (D := fun x ↦ rotate k x D h) fun x ↦ rotated k x hf h

noncomputable def rate (D : Joint) (x : Ks) := SingleHint.real k (rotate k x D)

noncomputable def resample (D : Joint) := |SingleHint.real k D - 𝔼 x, rate k D x|

noncomputable def jump (D : Joint) := |SingleHint.real k D - step (rate k D) origin|

theorem start (D : Joint) : rate k D origin = SingleHint.real k D := by
  have he : rotate k origin D = D := by
    funext h
    refine congrArg D (funext fun c ↦ ?_)
    simp [HintCycles.entry]
  rw [rate,he]

theorem shift (x : Ks) (i : I) (D : Joint) :
    rotate k (flip i origin) (rotate k x D) = rotate k (flip i x) D := by
  have he : Parity.combine (flip i origin) x = flip i x := by
    funext j
    by_cases h : j = i <;> simp [Parity.combine, VertexHint.flip, h]
  funext h
  unfold rotate
  rw [VertexHint.combine,he]

theorem mix {α : Type} [Fintype α] (P : ProbComp α) (D : α → Joint) :
    SingleHint.real k (fun h X ↦ P >>= fun a ↦ D a h X) =
      expectation P fun a ↦ SingleHint.real k (D a) := by
  unfold SingleHint.real SingleHint.answer score
  simp only [HelperEntropy.exchange]
  refine Finset.expect_congr rfl fun s _ ↦ Finset.expect_congr rfl fun t _ ↦ ?_
  rw [probOutput_congr rfl (evalDist_bind_bind_swap _ _ _)]
  exact PartialSearch.event _ _

theorem current (D : Joint) :
    SingleHint.real k (smooth k D) = expectation R₀ (rate k D) :=
  mix k R₀ (fun x ↦ rotate k x D)

theorem exchange {α β : Type} [Fintype α] [Fintype β] (P : ProbComp α) (F : α → β → ℝ) :
    expectation P (fun x ↦ 𝔼 y, F x y) = 𝔼 y, expectation P (fun x ↦ F x y) := by
  simp only [expectation,Finset.mul_expect,← Finset.expect_sum_comm]

theorem changed (D : Joint) :
    step (rate k (smooth k D)) origin = expectation R₀ (step (rate k D)) := by
  unfold step
  rw [exchange]
  refine Finset.expect_congr rfl fun i _ ↦ ?_
  have he := mix k R₀ (fun x ↦ rotate k (flip i origin) (rotate k x D))
  change SingleHint.real k (fun h X ↦ R₀ >>= fun x ↦
    rotate k (flip i origin) (rotate k x D) h X) = _
  rw [he]
  refine congrArg (expectation R₀) (funext fun x ↦ ?_)
  rw [shift]
  rfl

theorem identity (D : Joint) : resample k D = W * jump k (smooth k D) := by
  have he := FlipAverage.identity (rate k D)
  rw [start] at he
  rw [resample,he,abs_mul,abs_of_nonneg (FlipAverage.nonneg _ _),jump,current,changed]
  rw [← SquaredBias.expectation_sub]
  rfl

end

/-! ## Replacing all vertex bits by independent bits -/

section
variable (k : ℕ)
local notation "d" => aux k
local notation "I" => Fin (aux k)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "ideal" => ($ᵗ Table k)
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool
local notation "origin" => (fun _ : Fin (aux k) ↦ false)

theorem reindex (s : Ks) (t : Rows) (D : Joint) :
    (𝔼 x, answer k s t ((rotate k x D) (hint k s t))) =
      𝔼 x, answer k s t (D (hint k x t)) := by
  refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun x ↦ ?_
  unfold rotate
  rw [VertexHint.combine]
  rfl

theorem fresh_eq (D : Joint) :
    (𝔼 x, rate k D x) = 𝔼 t, 𝔼 x, 𝔼 s, answer k s t (D (hint k x t)) := by
  unfold rate SingleHint.real
  conv_rhs =>
    arg 2
    ext
    rw [Finset.expect_comm]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun t _ ↦ reindex k s t D

theorem reference (D : Joint) :
    SingleHint.uniform k D = 𝔼 t, 𝔼 x, 𝔼 _s : Ks, score ideal (D (hint k x t)) := by
  simp only [Finset.expect_const Finset.univ_nonempty]
  conv_rhs => rw [Finset.expect_comm]
  simp only [PairSyndrome.fresh k _ (fun h ↦ score ideal (D h)),
    Finset.expect_const Finset.univ_nonempty,SingleHint.uniform]

theorem baseline {D : Joint} {P : Polynomial ℕ} {δ : ℝ}
    (hf : Fits k D (P.eval k)) (hc : cost ((FirstMask.budget P).eval k) δ) :
    |(𝔼 x, rate k D x) - SingleHint.uniform k D| ≤ δ := by
  rw [fresh_eq,reference]
  simp only [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  simp only [SingleHint.formula]
  exact (Finset.abs_expect_le _ _).trans
    (SignedError.finite k P (hf (hint k x t)) (SingleHint.hidden k t) hc)

theorem close {D : Joint} {P : Polynomial ℕ} {δ : ℝ}
    (hf : Fits k D (P.eval k)) (hc : cost ((FirstMask.budget P).eval k) δ) :
    |SingleHint.loss k D - resample k D| ≤ δ := by
  unfold SingleHint.loss resample
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact baseline k (P := P) hf hc

theorem unchanged (x : Ks) (D : Joint) :
    SingleHint.uniform k (rotate k x D) = SingleHint.uniform k D :=
  PairSyndrome.fresh k x (fun h ↦ score ideal (D h))

theorem worst (D : Joint) : ∃ x, ∀ y, SingleHint.loss k (rotate k y D) ≤
    SingleHint.loss k (rotate k x D) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun y ↦ SingleHint.loss k (rotate k y D)) Finset.univ_nonempty
  exact ⟨x,fun y ↦ hx y (Finset.mem_univ _)⟩

theorem reverse (hn : 0 < d) (D : Joint) {δ : ℝ}
    (hj : ∀ x, SingleHint.loss k (rotate k x D) ≤ δ) :
    jump k D ≤ SingleHint.loss k D + δ := by
  refine (abs_sub_le _ (SingleHint.uniform k D) _).trans (add_le_add le_rfl ?_)
  have : Nonempty I := ⟨⟨0,hn⟩⟩
  unfold step
  rw [abs_sub_comm,← Finset.expect_const (ι := I) Finset.univ_nonempty (SingleHint.uniform k D),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  simpa only [SingleHint.loss,unchanged,rate] using hj (flip i origin)

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenVertex
