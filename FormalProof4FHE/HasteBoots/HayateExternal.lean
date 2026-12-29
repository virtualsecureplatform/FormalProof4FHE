module
public import FormalProof4FHE.HasteBoots.HayateMeasured

@[expose] public section
/-!
# External decisions on the ordinary verifier state

The claimed batch and external verdict can both be read directly
from the final state. A pointwise implication on accepting runs
suffices. A quantitative version permits a separately bounded gap.
-/
namespace FormalProof4FHE.HasteBoots.HayateExternal

open HayateByteDomain (D X)
open HayateByteCalls (Verifier)
open HayateClean (Work)
open HayateReversible (Circuit)
open HayateMeasured (Test Holds probability ordinary Sound error split mono unobserved)
open HayateResult (Check breach)
open HayateSecurity (fails)
open HayateExtractor (recover)
open HayateCircuit (Claim)
open HayateWired (Submission)
open Protocol13NoPowSecurity (GoldPbsOutput)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 22500

variable {n i k o : ℕ} {S R : Type} [Fintype R] [DecidableEq R]
    (a : Check (D n) (X n) S k) (v : Verifier n S) (steps : ℕ)
    (p : Circuit (D n) (X n) R) (q : ℕ) (init : Work (D n) (X n) R → S)
    (verify : S → Prop) (claim : S → Claim k)

def covers : Test n S := fun t z => a.accept t z ∧ a.claim z.1 = claim z.1

def gap : Test n S := fun t z => verify z.1 ∧ ¬ covers a claim t z

def failed (s : S) := verify s ∧ fails (claim s)

theorem transfer (ok : Sound a v steps p q init) :
    ordinary v steps p q init (failed verify claim) ≤
      probability v steps p q init (gap a verify claim) + 1/2^131 := by
  rw [unobserved]
  refine (split v steps p q init _ (breach a) ?_).trans
    (add_le_add le_rfl (error _ _ _ _ _ _ ok))
  intro w z bad
  by_cases pass : covers a claim (HayateByteCalls.tapes n w)
      (HayateByteCalls.final v w (init z) steps)
  · exact .inr ⟨pass.1,pass.2.symm ▸ bad.2⟩
  exact .inl ⟨bad.1,pass⟩

theorem pq128 (ok : Sound a v steps p q init)
    (extra : probability v steps p q init (gap a verify claim) ≤ 7/2^131) :
    ordinary v steps p q init (failed verify claim) ≤ 1/2^128 :=
  (transfer a v steps p q init verify claim ok).trans
    ((add_le_add extra le_rfl).trans (by norm_num))

theorem exact (ok : Sound a v steps p q init)
    (matchesAll : Holds v steps init (fun t z => verify z.1 → covers a claim t z)) :
    ordinary v steps p q init (failed verify claim) ≤ 1/2^131 := by
  rw [unobserved]
  refine (mono v steps p q init ?_).trans (error _ _ _ _ _ _ ok)
  intro w z bad
  obtain ⟨pass,eq⟩ := matchesAll w z bad.1
  exact ⟨pass,eq.symm ▸ bad.2⟩

theorem recovery (ok : Sound a v steps p q init)
    (matchesAll : Holds v steps init (fun t z => verify z.1 → covers a claim t z)) :
    ordinary v steps p q init (fun z => verify z ∧ recover (claim z) = none) ≤ 1/2^131 := by
  simp only [HayateExtractor.failure]
  exact HayateExternal.exact _ _ _ _ _ _ _ _ ok matchesAll

variable (x : S → Submission i k o)

def wired : Test n S := fun t z => covers a (fun s => (x s).batch) t z ∧ (x z.1).matched
def outside : Test n S := fun t z => verify z.1 ∧ ¬ wired a x t z

theorem wires (ok : Sound a v steps p q init)
    (matchesAll : Holds v steps init (fun t z => verify z.1 → wired a x t z)) :
    ordinary v steps p q init (fun s => verify s ∧ (x s).breach) ≤ 1/2^131 := by
  rw [unobserved]
  refine (mono v steps p q init ?_).trans (error _ _ _ _ _ _ ok)
  intro w z bad
  obtain ⟨⟨pass,eq⟩,linked⟩ := matchesAll w z bad.1
  exact ⟨pass,eq.symm ▸ Submission.breach_failure _ linked bad.2⟩

variable (plain : S → (Fin o → GoldPbsOutput) → Prop)

def honest (s : S) := ¬ plain s (x s).canonical
def failure (s : S) := verify s ∧ ((x s).breach ∨ ¬ plain s (x s).outputs)

theorem total (ok : Sound a v steps p q init) :
    ordinary v steps p q init (failure verify x plain) ≤
      probability v steps p q init (outside a verify x) + ordinary v steps p q init (honest x plain) +
        1/2^131 := by
  rw [unobserved,unobserved]
  refine (split v steps p q init (fun t z => outside a verify x t z ∨ honest x plain z.1)
    (breach a) ?_).trans (add_le_add (split v steps p q init _ _ fun _ _ h => h)
      (error _ _ _ _ _ _ ok))
  intro w z bad
  let y := HayateByteCalls.final v w (init z) steps
  by_cases pass : wired a x (HayateByteCalls.tapes n w) y
  · by_cases wrong : (x y.1).breach
    · exact .inr ⟨pass.1.1,pass.1.2.symm ▸ (x y.1).breach_failure pass.2 wrong⟩
    have eq : (x y.1).outputs = (x y.1).canonical :=
      by_contra fun ne => wrong (.inl (.inr ne))
    exact .inl (.inr (fun yes => bad.2.elim wrong (fun no => no (eq.symm ▸ yes))))
  exact .inl (.inl ⟨bad.1,pass⟩)

theorem wired_pq128 (ok : Sound a v steps p q init)
    (extra : probability v steps p q init (outside a verify x) +
      ordinary v steps p q init (honest x plain) ≤ 7/2^131) :
    ordinary v steps p q init (failure verify x plain) ≤ 1/2^128 :=
  (total a v steps p q init verify x plain ok).trans
    ((add_le_add extra le_rfl).trans (by norm_num))

end
end FormalProof4FHE.HasteBoots.HayateExternal
