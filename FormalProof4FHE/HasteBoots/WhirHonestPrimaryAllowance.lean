module
public import FormalProof4FHE.HasteBoots.WhirHonestPrimarySize

@[expose] public section
/-! Charge collection overflow only when the actual primary length leaves space for the capped collector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrimaryAllowance
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (collectState)
open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestPrimaryRun (FitsAt)
open WhirHonestPrimarySize (work bounds)
open WhirHonestWideRelease (collection overflow late)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def counted (w : World) :=
  min (cost (collectState u recipes space aux l fields) w) (collection u l 8) +
    work u recipes space aux l fields w

def accepted (q : ℕ) (w : World) :=
  value (verifier u recipes space aux l fields) w ≠ none ∧
    counted u recipes space aux l fields w ≤ q

theorem measured (q : ℕ) (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none)
    (fit : FitsAt u recipes space aux l fields q w) :
    accepted u recipes space aux l fields q w :=
  ⟨ok,(Nat.add_le_add_right (min_le_left _ _) _).trans
    ((WhirHonestPrimarySize.exact u recipes space aux l fields q w ok).mp fit)⟩

theorem primary (q : ℕ) (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none)
    (small : 2^19 + 14 + 11 * 16144 + 11 * (2 * (work u recipes space aux l fields w / 7)) +
      work u recipes space aux l fields w ≤ q) :
    accepted u recipes space aux l fields q w := by
  obtain ⟨left,right,_⟩ := bounds u recipes space aux l fields w ok
  refine ⟨ok,(Nat.add_le_add_right (min_le_right _ _) _).trans ?_⟩
  unfold collection
  rw [WhirHonestShortRelease.formula]
  have roots := WhirHonestWideDimensions.roots l
  have le := Nat.mul_le_mul (WhirHonestWideLookup.requests_le u)
    (show min u.base.fuel 8 + 3 ≤ 11 by omega)
  omega

def missed (q : ℕ) := {w | accepted u recipes space aux l fields q w ∧
  ¬ FitsAt u recipes space aux l fields q w}

theorem residual (q : ℕ) :
    law (missed u recipes space aux l fields q) ≤ (q : ENNReal) * WhirHonestScalarLoss.loss 8 := by
  by_cases small : collection u l 8 ≤ q
  · refine (measure_mono ?_).trans ((WhirHonestWideRelease.long u recipes space aux l fields 8
      (by decide)).trans ?_)
    · rintro w ⟨⟨ok,fit⟩,bad⟩
      change collection u l 8 < cost (collectState u recipes space aux l fields) w
      apply lt_of_not_ge
      intro short
      unfold counted at fit
      rw [min_eq_left short] at fit
      exact bad ((WhirHonestPrimarySize.exact u recipes space aux l fields q w ok).mpr fit)
    · unfold overflow
      split
      · exact bot_le
      · rename_i h
        unfold collection at small
        rw [min_eq_right (le_of_not_ge h)] at small
        gcongr
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    rintro w ⟨⟨ok,fit⟩,bad⟩
    apply bad
    apply (WhirHonestPrimarySize.exact u recipes space aux l fields q w ok).mpr
    unfold counted at fit
    omega

end
end FormalProof4FHE.HasteBoots.WhirHonestPrimaryAllowance
