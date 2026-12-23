import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeRemainder

/-! # Arbitrary functions of separate parity features for each output -/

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

abbrev Features (j : ℕ) := Finset (Fin (dimension j)) → ℝ

noncomputable def observeModes (A : Menu k) (t : Secret k) : Features k :=
  fun a ↦ if a ∈ A then wave k a t else 0

theorem feature_span (A : Menu k) :
    ∃ C : Menu k, C.card ≤ 2^A.card ∧
      ∀ h : Features k → ℝ, SupportedBy k C (fun t ↦ h (observeModes k A t)) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨{∅},by simp,fun h ↦ ?_⟩
    have hz (t) : observeModes k ∅ t = fun _ ↦ 0 := by ext; simp [observeModes]
    simpa [hz,wave] using
      SupportedBy.scale (h (fun _ ↦ 0)) (SupportedBy.atom (k := k) (A := {∅}) ∅ (by simp))
  | @insert a A ha ih =>
    obtain ⟨C,hc,hu⟩ := ih
    let L := fuse k {a} C
    refine ⟨C ∪ L,?_,fun h ↦ ?_⟩
    · have hl : L.card ≤ C.card := by simpa [L] using fuse_size k {a} C
      rw [Finset.card_insert_of_notMem ha,pow_succ]
      exact (Finset.card_union_le _ _).trans (by omega)
    let p := fun (b : ℝ) (v : Features k) ↦ h (Function.update v a b)
    let u := fun v ↦ (p 1 v + p (-1) v)/2
    let w := fun v ↦ (p 1 v - p (-1) v)/2
    have he : (fun t ↦ h (observeModes k (insert a A) t)) =
        fun t ↦ u (observeModes k A t) + wave k a t * w (observeModes k A t) := by
      funext t
      have hm : observeModes k (insert a A) t =
          Function.update (observeModes k A t) a (wave k a t) := by
        funext b
        by_cases hb : b = a <;> simp [observeModes,hb]
      rw [hm]
      change p (wave k a t) (observeModes k A t) = _
      unfold u w
      rcases eq_or_eq_neg_of_abs_eq (by simpa using wave_abs k a t :
        |wave k a t| = |(1:ℝ)|) with ht | ht <;> rw [ht] <;> linarith
    rw [he]
    exact .add (support_mono k C _ Finset.subset_union_left (hu u))
      (support_mono k L _ Finset.subset_union_right
        (support_mul k {a} C (.atom a (by simp)) (hu w)))

variable (sets : Fin (dimension k) → Menu k)

def FeatureOutputs (g : Secret k → Secret k) :=
  ∀ j, ∃ h : Features k → Bool, ∀ t, g t j = h (observeModes k (sets j) t)

theorem feature_list (b : ℕ) (hb : ∀ j, 2^(sets j).card ≤ b) :
    ∃ A : Menu k, A.card ≤ N*b ∧ ∀ g, FeatureOutputs k sets g →
      SupportedBy k A (fun t ↦ overlap k (g t) t) := by
  choose C hc hu using fun j ↦ feature_span k (sets j)
  let L := fun i : I ↦ fuse k {{i}} (C i)
  refine ⟨Finset.univ.biUnion L,?_,fun g hg ↦ ?_⟩
  · have hl (j) : (L j).card ≤ b := by
      refine (fuse_size _ _ _).trans ?_
      simpa using (hc j).trans (hb j)
    exact Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun i _ ↦ hl i).trans (by simp))
  refine support_sum k _ _ (fun j t ↦ matchSign (g t j) (t j)) fun j ↦ ?_
  obtain ⟨h,he⟩ := hg j
  have hm : (fun t ↦ matchSign (g t j) (t j)) =
      fun t ↦ wave k {j} t * matchSign false (h (observeModes k (sets j) t)) := by
    funext t
    rw [he]
    cases h (observeModes k (sets j) t) <;> cases ht : t j <;> norm_num [wave,matchSign,ht]
  rw [hm]
  exact support_mono k (L j) _ (Finset.subset_biUnion_of_mem L (Finset.mem_univ j))
    (support_mul k {{j}} (C j) (.atom {j} (by simp)) (hu j (fun v ↦ matchSign false (h v))))

noncomputable def featureHit (x : X) :=
  if FeatureOutputs k sets (Feedback.Basin.update k plan f x)
    then reward k f x (actual k x) else 0

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (plans : ∀ j, Feedback.Plan j) (lists : ∀ j, Fin (dimension j) → Menu j)

include hl hf in
theorem feature_secure (P : Polynomial ℕ) (hp : ∀ j i, 2^(lists j i).card ≤ P.eval j) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (featureHit j (F j) (plans j) (lists j)))) := by
  choose A ha hu using fun j ↦ feature_list j (lists j) _ (hp j)
  have hs : Sparse A := ⟨size*P,fun j ↦ by rw [Polynomial.eval_mul,size_eq]; exact ha j⟩
  refine negligible_of_le ?_ (sparse_fitted hl B F hf plans A hs)
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Span.mono_E
  intro x
  unfold featureHit
  split
  next h =>
    have he : scoreModel j (F j) (plans j) (A j) x := hu j _ h
    rw [fittedHit,ite_eq_left he]
  exact fitted_pos _ _ _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
