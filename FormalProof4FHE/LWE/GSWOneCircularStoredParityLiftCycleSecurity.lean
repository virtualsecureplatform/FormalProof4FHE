import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleRandom

/-! # Equivalence with one hidden random step on a genuine stored key -/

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

def RandomSecurity : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j), Small O B →
    negligible (fun j ↦ ENNReal.ofReal (stepGap j (O j)))

theorem random_of_pseudo (hp : Pseudorandom) : RandomSecurity := by
  intro B O ho
  let F := fun j (z : Edges j) ↦ |test j (O j) z|
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (F j) Finset.univ_nonempty
  have ht := (pseudo_iff.mp hp) _ _ (translated_size ho a)
  refine negligible_of_le ?_ (negligible_ofReal_add ht ((pseudo_iff.mp hp) _ _ ho))
  intro j
  apply ENNReal.ofReal_le_ofReal
  dsimp only
  rw [stepGap,← test_zero,← test_zero,test_alter,add_zero]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ le_rfl
  unfold walk
  apply (Finset.abs_expect_le _ _).trans
  refine Finset.expect_le Finset.univ_nonempty fun p _ ↦ ?_
  apply (Finset.abs_expect_le _ _).trans
  exact Finset.expect_le Finset.univ_nonempty fun c _ ↦ ha j _ (Finset.mem_univ _)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem quadratic (f : ℕ → ℝ) (hf : negligible (fun j ↦ ENNReal.ofReal (f j))) :
    negligible (fun j ↦ ENNReal.ofReal (((dimension j * dimension j : ℕ):ℝ)*f j)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hf (size*size))
  intro j
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,Polynomial.eval_mul,size_eq]

theorem pseudo_of_random (hl : Hard dimension) (hs : RandomSecurity) : Pseudorandom := by
  apply pseudo_iff.mpr
  intro B O ho
  let F := fun j (z : Edges j) ↦ stepGap j (alter j z (O j))
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (F j) Finset.univ_nonempty
  have ht := hs _ _ (translated_size ho a)
  have hb := quadratic _ (negligible_ofReal_add ht ht)
  have hm := quadratic _ (negligible_ofReal_add (negligible_ofReal_add hb hb) hb)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hm (secure hl B O ho))
  filter_upwards [Filter.eventually_ge_atTop 7] with j hj
  apply ENNReal.ofReal_le_ofReal
  have he := finite_bound j hj (O j) (ε := F j (a j)) (fun z ↦ ha j z (Finset.mem_univ _))
  have h := abs_sub_le (Leakage.gap j (StoredParity.signal (native j) (publicSamples j))
    (readout j (O j))) (score j (O j)) 0
  simp only [sub_zero] at h
  exact h.trans (add_le_add he le_rfl)

theorem circular_iff_walk (hl : Hard dimension) : Circular ↔ RandomSecurity :=
  ⟨fun hc ↦ random_of_pseudo (pseudorandom_of_oneWay ((circular_iff_oneWay hl).mp hc)),
    fun hs ↦ (circular_iff_oneWay hl).mpr (pseudorandom_iff_oneWay.mp (pseudo_of_random hl hs))⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
