import FormalProof4FHE.LWE.GSWOneCircularStoredParitySignedSIS
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileTagResidual

/-! # Signed SIS with only a partial restriction on the output -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

theorem first_cover (T : Finset (Fin M)) (i : Fin (prime k ^ 2)) (U : Finset (Fin N))
    (hc : covers k T i U) : covers k (insert j₀ T) i U := by
  have he : pairs k (insert j₀ T) = pairs k T := by
    have h0 : pairAt k j₀ = ∅ := by rw [Swap.first,pairAt,Fin.addCases_left]
    unfold pairs
    rw [Finset.image_insert,h0]
    ext p
    simp only [Finset.mem_erase,Finset.mem_insert]
    tauto
  unfold covers edges
  rw [he]
  exact hc

def StableEverywhere (τ : Tags k) (c : ℕ) := ∀ X, stableTag k f τ c X

theorem preserve_stable {τ : Tags k} {c : ℕ} (h : StableEverywhere k f τ c)
    (G : View k → View k) (r : Batch k → Batch k)
    (hr : ∀ x z, z j₀ = 0 → G (save (x + (0,z))) = save (r x + (0,z))) :
    StableEverywhere k (f ∘ G) τ c := by
  intro X
  obtain ⟨T,i,U,ht,hu,hs⟩ := h (r X)
  refine ⟨insert j₀ T,i,U,first_cover k T i U ht,hu,?_⟩
  intro Y hm hb
  let z := Y.2 - X.2
  have hz (j) (hj : j ∈ insert j₀ T) : z j = 0 := sub_eq_zero.mpr (hb j hj)
  have h0 := hr X 0 rfl
  simp only [Prod.mk_zero_zero,add_zero] at h0
  have hy := hr X z (hz j₀ (Finset.mem_insert_self _ _))
  rw [show X + (0,z) = Y by ext <;> simp [z,hm]] at hy
  simp only [outputTag,Function.comp_apply,h0,hy]
  refine hs _ (by simp) ?_
  intro j hj
  simp [hz j (Finset.mem_insert_of_mem hj)]

theorem stable_edit {τ : Tags k} {c : ℕ} (h : StableEverywhere k f τ c) (i : Carry.IndexAt k) :
    StableEverywhere k (Equation.reverse k f i) τ c := by
  apply preserve_stable k f h (Carry.edit k (Carry.roll k i))
    (fun x ↦ (x.1,Function.update x.2 j₀ (Carry.roll k i (x.2 j₀))))
  intro x z hz
  simp only [Carry.edit,unpack,readView_storeTranscript,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,
    add_zero,Pi.add_apply,hz]
  apply congrArg (storeTranscript (native k))
  refine Prod.ext rfl ?_
  funext j
  by_cases he : j = j₀ <;> simp [he,hz]

theorem stable_erase {τ : Tags k} {c : ℕ} (h : StableEverywhere k f τ c)
    (a : Option (Fin N)) : StableEverywhere k (Homogeneous.erase k f a) τ c := by
  cases a with
  | none => exact h
  | some i =>
    apply preserve_stable k f h (Homogeneous.clear k i)
      (fun x ↦ (x.1 - Kernel.spike k i (x.2 j₀),Function.update x.2 j₀ 0))
    intro x z hz
    simp only [Homogeneous.clear,unpack,readView_storeTranscript,Prod.mk_add_mk,Prod.fst_add,
      Prod.snd_add,add_zero,Pi.add_apply,hz]
    apply congrArg (storeTranscript (native k))
    refine Prod.ext rfl ?_
    funext j
    by_cases he : j = j₀ <;> simp [he,hz]

abbrev Choices := Fin (prime k ^ 2) → (Fin k ↪ Fin (depth k))
def selection (ι : Choices k) : Tags k := fun i s l ↦ s (ι i l)

theorem projected_secure (hl : Hard depth) (B : Polynomial ℕ) (c : ℕ)
    (F : ∀ j, Guess j) (ι : ∀ j, Choices j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (hc : ∀ j, StableEverywhere j (F j) (selection j (ι j)) c) :
    negligible (fun j ↦ ENNReal.ofReal (BinaryMatrix.success j (F j))) := by
  apply (BinaryMatrix.equivalent F).mp
  apply (Relation.equivalent F).mp
  apply (Planted.equivalent F).mp
  choose a ha using fun j ↦ Homogeneous.backward j (F j)
  let G := fun j ↦ Homogeneous.erase j (F j) (a j)
  choose i hi using fun j ↦ Equation.choose_reverse j (G j)
  let H := fun j ↦ Equation.reverse j (G j) (i j)
  have hs (j) : StableEverywhere j (H j) (selection j (ι j)) c :=
    stable_edit j _ (stable_erase j _ (hc j) _) _
  have he : negligible (fun j ↦ ENNReal.ofReal (wins j (H j))) := by
    apply residual_secure hl (queryPoly (queryPoly (Homogeneous.Gates.budget B))) c H
      (fun j ↦ selection j (ι j)) (fun j l ↦ select_balanced (ι j l))
    · intro j l m
      exact Equation.Gates.undo j (Homogeneous.Gates.erase_size j (F j) (a j)
        (grid j l (.inl (ι j l m))) (hf j _)) (i j)
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro j
    apply ENNReal.ofReal_le_ofReal
    have hx : ∀ X, stableTag j (H j) (selection j (ι j)) c X := hs j
    simp [remaining,mass,hx,expectation_const]
  refine Homogeneous.Gates.transfer (h := fun j ↦ Equation.success j (G j)) ?_ ha
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he (Tangent.Clique.Direct.Flip.Original.size+2))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [Polynomial.eval_add,Polynomial.eval_ofNat,size_eq,Nat.cast_add,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hi j hj)


def signedPrefix (G : SignedSIS.Solver k) : Guess k :=
  BinarySearch.project k (SignedSIS.project k ∘ G)

/-- Only k magnitudes of the secret prefix on one sample-dependent line
need certificates. All other output coordinates can use the entire view. -/
theorem signed_secure (hl : Hard depth) (B : Polynomial ℕ) (c : ℕ)
    (G : ∀ j, SignedSIS.Solver j) (ι : ∀ j, Choices j)
    (hg : ∀ j, Fits j (signedPrefix j (G j)) (B.eval j))
    (hc : ∀ j, StableEverywhere j (signedPrefix j (G j)) (selection j (ι j)) c) :
    negligible (fun j ↦ ENNReal.ofReal (SignedSIS.success j (G j))) := by
  refine negligible_of_eventuallyLE ?_ (projected_secure hl B c _ ι hg hc)
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact ENNReal.ofReal_le_ofReal ((SignedSIS.forward j hj _).trans (BinarySearch.forward j _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
