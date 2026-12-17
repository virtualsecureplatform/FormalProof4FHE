import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeCoordinates

/-! # Response bits with local descriptions depending on the key -/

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

variable (d : ℕ)

def Piecewise (g : Secret k → Bool) : Prop :=
  ∃ (p : Finset (Finset (Fin (dimension k)) × Secret k)),
    ∀ t : Secret k, (if g t then (1:ℝ) else 0) =
      ∑ a ∈ p, if a.1.card ≤ d ∧ (∀ i ∈ a.1, t i = a.2 i) then (1:ℝ) else 0

def Depends (g : Secret k → Bool) : Prop :=
  ∃ s : Finset I, s.card ≤ d ∧ ∀ u v : Secret k, (∀ i ∈ s, u i = v i) → g u = g v

theorem depends_pieces (g : Secret k → Bool) (h : Depends k d g) : Piecewise k d g := by
  obtain ⟨s,hs,he⟩ := h
  let p := fun t : ↥s → Bool ↦ (s,fill k s t)
  have hp : Function.Injective p := by
    intro u v huv
    have ht : fill k s u = fill k s v := congrArg Prod.snd huv
    funext i
    simpa [fill,i.property] using congrFun ht i.val
  refine ⟨(Finset.univ.filter (fun t ↦ g (fill k s t))).image p,?_⟩
  intro t
  have hi (i) (h : i ∈ s) : t i = fill k s (takeBits k s t) i := by
    simp [fill,takeBits,h]
  have hv (u : ↥s → Bool) : (∀ i ∈ s, t i = fill k s u i) ↔ takeBits k s t = u := by
    constructor
    · intro hu
      funext i
      simpa [fill,takeBits,i.property] using hu i.val i.property
    rintro rfl
    exact hi
  rw [Finset.sum_image hp.injOn]
  simp only [p,hs,true_and,hv,Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_univ,he _ _ hi]

def LocalOutputs (g : Secret k → Secret k) : Prop :=
  ∀ i, Piecewise k d (fun t ↦ g t i)

theorem local_score (g : Secret k → Secret k) (h : LocalOutputs k d g) :
    SupportedBy k (shortMenu k d) (fun t ↦ overlap k (g t) t) := by
  unfold overlap
  apply support_sum k _ Finset.univ (fun i t ↦ matchSign (g t i) (t i))
  intro i
  obtain ⟨p,hp⟩ := h i
  let sign := fun t : Secret k ↦ matchSign false (t i)
  let hit := fun (a : Finset I × Secret k) (t : Secret k) ↦
    if a.1.card ≤ d ∧ (∀ j ∈ a.1, t j = a.2 j) then (1:ℝ) else 0
  have hv : SupportedBy k (shortMenu k d) sign := by
    have hs : ({i} : Finset I) ∈ shortMenu k d := short_contains _ _ _ (by simp)
    have hu : wave k {i} = sign := by funext t; simp [wave,sign]
    rw [← hu]
    exact .atom _ hs
  have ht (a : Finset I × Secret k) :
      SupportedBy k (shortMenu k d) (fun t ↦ hit a t * sign t) := by
    by_cases ha : a.1.card ≤ d
    · refine support_mono k (insert i a.1).powerset _
        (fun s hs ↦ short_contains k s d ((Finset.card_le_card
          (Finset.mem_powerset.mp hs)).trans ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ha 1)))) (coordinate_support k _ _ ?_)
      intro u v he
      have hu (j) (hj : j ∈ a.1) := he j (Finset.mem_insert_of_mem hj)
      have hh : (∀ j ∈ a.1, u j = a.2 j) ↔ (∀ j ∈ a.1, v j = a.2 j) :=
        ⟨fun h j hj ↦ (hu j hj).symm.trans (h j hj),fun h j hj ↦ (hu j hj).trans (h j hj)⟩
      simp only [hit,sign,he i (Finset.mem_insert_self _ _),hh]
    simp only [hit,ha,false_and,ite_false,zero_mul]
    exact .zero
  have he : (fun t ↦ matchSign (g t i) (t i)) = fun t ↦
      sign t + (-2:ℝ) * ∑ a ∈ p, hit a t * sign t := by
    funext t
    rw [← Finset.sum_mul]
    have hu : (if g t i then (1:ℝ) else 0) = ∑ a ∈ p, hit a t := hp t
    rw [← hu]
    cases g t i <;> cases hti : t i <;> norm_num [sign,matchSign,hti]
  rw [he]
  exact .add hv (.scale _ (support_sum k _ p _ ht))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
