import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeCapture

/-! # Different unknown coordinate sets for different response bits -/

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

variable (A C : Menu k)

theorem support_mono {h : Secret k → ℝ} (ha : A ⊆ C) (hh : SupportedBy k A h) :
    SupportedBy k C h := by
  induction hh with
  | atom a hs => exact .atom _ (ha hs)
  | add _ _ ih ig => exact .add ih ig
  | scale c _ ih => exact .scale _ ih
  | zero => exact .zero

theorem constant_support (c : ℝ) : SupportedBy k S.powerset (fun _ ↦ c) := by
  have h : SupportedBy k S.powerset (wave k ∅) := .atom _ (by simp)
  rw [show wave k ∅ = fun _ ↦ 1 by funext t; simp [wave]] at h
  simpa only [mul_one] using SupportedBy.scale c h

theorem coordinate_support (h : Secret k → ℝ)
    (hs : ∀ u v, (∀ i ∈ S, u i = v i) → h u = h v) :
    SupportedBy k S.powerset h := by
  induction S using Finset.induction_on generalizing h with
  | empty =>
    have he : h = fun _ ↦ h (fun _ ↦ false) := funext fun u ↦ hs u _ (by simp)
    rw [he]
    exact constant_support _ _ _
  | @insert i s hi ih =>
    let g := fun (b : Bool) (u : Secret k) ↦ h (Function.update u i b)
    have hg (b : Bool) : SupportedBy k s.powerset (g b) := by
      apply ih
      intro u v he
      apply hs
      intro j hj
      by_cases hj' : j = i
      · simp [hj']
      have hj'' := (Finset.mem_insert.mp hj).resolve_left hj'
      simp [hj',he j hj'']
    let p := insert i s
    have hsub : s.powerset ⊆ p.powerset :=
      Finset.powerset_mono.mpr (Finset.subset_insert i s)
    have hh (b : Bool) :
        SupportedBy k p.powerset (fun t ↦ wave k {i} t * g b t) := by
      apply support_mono k (fuse k {{i}} s.powerset) _
      · intro a ha
        obtain ⟨⟨j,c⟩,hj,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hj',hc⟩ := Finset.mem_product.mp hj
        change j ∈ ({({i} : Finset I)} : Menu k) at hj'
        rw [Finset.mem_singleton] at hj'
        subst j
        apply Finset.mem_powerset.mpr
        exact Finset.sdiff_subset.trans (Finset.union_subset
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
          ((Finset.mem_powerset.mp hc).trans (Finset.subset_insert _ _)))
      exact support_wave_mul k _ _ _ (Finset.mem_singleton_self _) (hg b)
    have ha := SupportedBy.add (support_mono k _ _ hsub (hg false))
      (support_mono k _ _ hsub (hg true))
    have hb := SupportedBy.add (hh false) (SupportedBy.scale (-1) (hh true))
    have hu := SupportedBy.scale (1/2:ℝ) (SupportedBy.add ha hb)
    have he : h = fun t ↦ (1/2:ℝ) * ((g false t + g true t) +
        (wave k {i} t * g false t + -1 * (wave k {i} t * g true t))) := by
      funext t
      have ht : g (t i) t = h t := by simp [g]
      cases hx : t i <;> rw [hx] at ht <;> simp [wave,matchSign,hx,ht] <;> ring
    rw [he]
    exact hu

theorem support_sum {α : Type} (s : Finset α) (g : α → Secret k → ℝ)
    (hg : ∀ i, SupportedBy k A (g i)) :
    SupportedBy k A (fun t ↦ ∑ i ∈ s, g i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact .add (hg i) ih

variable (d : ℕ)

def shortMenu : Menu k := insert ∅ (Finset.univ.image (listed k d))

theorem short_contains (h : S.card ≤ d+1) : S ∈ shortMenu k d := by
  by_cases hs : S.Nonempty
  · obtain ⟨p,rfl⟩ := listed_all k S d hs h
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩)
  rw [Finset.not_nonempty_iff_eq_empty.mp hs]
  exact Finset.mem_insert_self _ _

theorem short_admissible : Admissible (fun j ↦ shortMenu j d) := by
  refine ⟨size^(d+1)+1+Polynomial.C (2^(d+1)),?_⟩
  intro j
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,
    Polynomial.eval_C,size_eq]
  refine ⟨d+1,?_,Nat.le_add_left _ _,?_⟩
  · refine (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right
      (Finset.card_image_le.trans ?_) 1).trans (Nat.le_add_right _ _))
    simp
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|hb
  · simp
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
  exact (listed_small _ _ _).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
