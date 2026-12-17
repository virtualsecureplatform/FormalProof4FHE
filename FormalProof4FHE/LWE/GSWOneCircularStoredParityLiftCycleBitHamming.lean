import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitTail

/-! # Hamming concentration for arbitrary efficient guesses after independent shifts -/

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


def atShift (z : Y) (x : X) : X := (x.1,x.2 + (0,expand k z))

noncomputable def pairLaw : ProbComp (Sample k) :=
  μ >>= fun u ↦ μ >>= fun v ↦ atShift k (v-u) <$> 𝒯

theorem read_shift (z : Y) (x : X) :
    f (save (atShift k z x).2) = shiftedGuess k f z (save x.2) := by
  simp only [atShift,shiftedGuess,Correction.shifted,unpack,readView_storeTranscript]

theorem pair_sample (g : X → ℝ) :
    expectation (pairLaw k) g = pairMean k (fun z ↦ expectation 𝒯 fun x ↦ g (atShift k z x)) := by
  simp only [pairLaw,Span.bind_E,expectation_map,pairMean]

theorem pair_parity_bound :
    |expectation (pairLaw k) (errChar k f S)| ≤ spread k f S := by
  have he (z : Y) (x : X) : errChar k f S (atShift k z x) =
      errChar k (shiftedGuess k f z) S x := by
    unfold errChar
    rw [read_shift k f z x]
    rfl
  rw [pair_sample,spread]
  simp only [pairMean,he,parityAt]
  exact (abs_mean _ _).trans (Span.mono_E _ fun _ ↦ abs_mean _ _)

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

include hl hf in
theorem pair_flat : Flat F pairLaw := by
  intro d
  choose p _ hp using fun j ↦ Finset.exists_max_image Finset.univ
    (fun p ↦ spread j (F j) (listed j d p)) Finset.univ_nonempty
  have he := parity_shifted hl B F hf (d+1) (fun j ↦ listed j d (p j))
    (fun j ↦ (listed_small _ _ _).1) (fun j ↦ (listed_small _ _ _).2)
  refine ⟨_,fun j ↦ spread_pos j (F j) (listed j d (p j)),he,?_⟩
  intro j a ha hd
  obtain ⟨q,rfl⟩ := listed_all j a d ha (hd.trans (Nat.le_succ _))
  exact (pair_parity_bound _ _ _).trans (hp j q (Finset.mem_univ _))

include hl hf in
theorem hamming_shift :
    negligible (fun j ↦ ENNReal.ofReal (tailMass j (F j) (pairLaw j))) :=
  tail_secure F pairLaw (pair_flat hl B F hf)

include hl hf in
theorem hamming_features (P : Polynomial ℕ) (h : ∀ j, BitFeatures j (P.eval j) (F j)) :
    negligible (fun j ↦ ENNReal.ofReal (tailMass j (F j) (target j))) :=
  tail_secure F target (fun d ↦ local_parity hl B F hf P h d)

noncomputable def contrastMass (g : Guess k) :=
  expectation 𝒯 fun x ↦ if f (save x.2) = x.1 ∧ Exceptional k (g (save x.2)) (f (save x.2))
    then (1:ℝ) else 0

theorem contrast_le (g : Guess k) : contrastMass k f g ≤ tailMass k g 𝒯 := by
  apply Span.mono_E
  intro x
  by_cases h : f (save x.2) = x.1
  · simp [h]
  simp only [h,false_and,ite_false]
  split <;> norm_num

include hl in
theorem contrast_secure (G : ∀ j, Guess j)
    (hg : ∀ j i, Builds (wires j) {fun v ↦ G j v i} (B.eval j)) (P : Polynomial ℕ)
    (h : ∀ j, BitFeatures j (P.eval j) (G j)) :
    negligible (fun j ↦ ENNReal.ofReal (contrastMass j (F j) (G j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (contrast_le j (F j) (G j)))
    (hamming_features hl B G hg P h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
