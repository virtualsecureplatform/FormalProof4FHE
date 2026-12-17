import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCertificate

/-! # The original key draws and reusable NAND invariant at the new radius -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {k : ℕ} (hk : Ready k)
include hk

theorem good_draws :
    Pr[GoodDraws (native k) (keyBound (budget k) k) |
      sampleKeyDraws (native k) (dimension k) (publicSamples k) (noise k)] = 1 := by
  rw [probEvent_goodDraws]
  suffices he : Pr[fun e ↦ (LatticeCrypto.centeredRepr e).natAbs ≤ keyBound (budget k) k |
      noise k] = 1 by rw [he, one_pow]
  apply le_antisymm probEvent_le_one
  have ht : Pr[fun _ ↦ True | noise k] = 1 := by simp
  rw [← ht]
  apply probEvent_mono
  exact fun x hx _ ↦ noise_bound hk x hx

theorem same_modulus : factor k * lookupModulus k = modulus k :=
  RecursiveFeatureBootstrapParameters.factor_mul_lookup k (capacity_of_budget _ _ (budget_ok hk))

local notation "cap" => capacity_of_budget (budget k) k (budget_ok hk)
local notation "G" => GSWQuadraticPreimageParameters.params k cap
local notation "Out" => outputBound (budget k) k

theorem reusable (s : Fin (dimension k) → Bool)
    (x y : GSWGadget.Ciphertext G (dimension k + 1))
    (c : Fin (dimension k) → GSWGadget.Ciphertext G (dimension k + 1))
    (b d : Bool)
    (hc : ∀ i, GSWGadget.NoiseBound G
      (GSWOperations.extendedSecret (GSWSelfKey.binaryEmbed s)) (c i)
      (GSWGadget.bitMessage (s i)) (radiusAt k))
    (hx : GSWGadget.NoiseBound G (GSWOperations.extendedSecret (GSWSelfKey.binaryEmbed s))
      x (GSWGadget.bitMessage b) Out)
    (hy : GSWGadget.NoiseBound G (GSWOperations.extendedSecret (GSWSelfKey.binaryEmbed s))
      y (GSWGadget.bitMessage d) Out) :
    let z := GSWBootstrap.bootstrap G c (GSWGadget.nand G x y) (level k cap) (oneCode k)
    GSWGadget.NoiseBound G (GSWOperations.extendedSecret (GSWSelfKey.binaryEmbed s))
      z (GSWGadget.bitMessage (!(b && d))) Out ∧
      GSWGadget.decrypt G (GSWSelfKey.binaryEmbed s) z (level k cap) = !(b && d) := by
  rw [← key hk] at hc
  exact ⟨noiseBound_refreshedNand _ _ (budget_ok hk) s x y c b d hc hx hy,
    decode_refreshedNand _ _ (budget_ok hk) s x y c b d hc hx hy⟩

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
