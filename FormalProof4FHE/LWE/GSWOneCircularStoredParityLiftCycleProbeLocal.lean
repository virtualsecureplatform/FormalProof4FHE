import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedback
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitHardKeys

/-! # Signed local tests of the secret on ordinary binary LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


open Affine.Digits
local notation "src" => Correction.source k
local notation "blind" => ($ᵗ Secret k)
variable (plan : Feedback.Plan k)

noncomputable def probeGap (H : Secret k → Batch k → ℝ) :=
  expectation src fun x ↦ H x.1 x.2 - mean k (H x.1)

theorem probe_gap_law (H : Secret k → Batch k → ℝ) :
    probeGap k H = (expectation src fun x ↦ H x.1 x.2) -
      expectation blind (fun s ↦ mean k (H s)) := by
  rw [probeGap,SquaredBias.expectation_sub]
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure,expectation_const]

theorem probe_sum {α : Type} [Fintype α] (H : α → Secret k → Batch k → ℝ) :
    probeGap k (fun s a ↦ ∑ i, H i s a) = ∑ i, probeGap k (H i) := by
  simp only [probeGap,mean,sum_expect,← Finset.sum_sub_distrib]

theorem probe_avg {α : Type} [Fintype α] (p : ProbComp α) (H : α → Secret k → Batch k → ℝ) :
    probeGap k (fun s a ↦ expectation p fun i ↦ H i s a) =
      expectation p (fun i ↦ probeGap k (H i)) := by
  unfold probeGap mean
  conv_rhs => rw [Public.swap]
  apply congrArg (expectation _)
  funext x
  rw [SquaredBias.expectation_sub,Public.swap ($ᵗ Batch k)]

def LocalSign (w : Secret k → ℝ) (d : ℕ) : Prop :=
  ∃ s : Finset I, s.card ≤ d ∧ ∃ v : (↥s → Bool) → ℝ,
    (∀ t, |v t| ≤ 1) ∧ ∀ a, w a = v (takeBits k s a)

theorem local_probe (w : Secret k → ℝ) (d : ℕ) (h : LocalSign k w d)
    (D' : Batch k → ℝ) {ε : ℝ} (hp : 0 ≤ ε) (he : ∀ z, |advantageAt k D' z| ≤ ε) :
    |probeGap k (fun s a ↦ w s * D' a)| ≤ 2^d * ε := by
  obtain ⟨s,hs,v,hv,hw⟩ := h
  have ha (x : X) :
      w x.1 * D' x.2 - mean k (fun a ↦ w x.1 * D' a) =
      ∑ t, v t * (if keep k (selected k s) x.1 = keep k (selected k s) (fill k s t)
        then D' x.2 - mean k D' else 0) := by
    simp [mean,expectation_const_mul,keep_eq,hw,mul_ite,mul_sub]
  rw [probeGap]
  simp_rw [ha,sum_expect,expectation_const_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht (t : ↥s → Bool) :
      |v t * Leakage.bias k D' (selected k s) (fill k s t)| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv t)).trans (restrict_bound k _ _ _ he)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ ht t)
  refine hu.trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    show Fintype.card (↥s → Bool) = 2^s.card by simp,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hp

theorem local_mul (w v : Secret k → ℝ) (d : ℕ)
    (h : LocalSign k w d) (g : LocalSign k v d) :
    LocalSign k (fun s ↦ w s * v s) (d+d) := by
  obtain ⟨s,hs,u,hu,hw⟩ := h
  obtain ⟨t,ht,y,hy,hv⟩ := g
  refine ⟨s ∪ t,(Finset.card_union_le _ _).trans (Nat.add_le_add hs ht),
    fun a ↦ u (fun i ↦ a ⟨i.val,Finset.mem_union_left t i.property⟩) *
      y (fun i ↦ a ⟨i.val,Finset.mem_union_right s i.property⟩),?_,?_⟩
  · intro a
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu _)).trans (hy _)
  intro a
  dsimp only
  rw [hw,hv]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
