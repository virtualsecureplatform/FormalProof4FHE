module
public import FormalProof4FHE.HasteBoots.HayateGame

@[expose] public section
/-!
# Relating the measured game to an external verifier

The external check and the claimed public inputs can depend on
the entire table. Charge any accepted path for which we cannot
produce the same claim in the modeled verifier. A wired batch
also has to select the stated output wires. Plaintext error
is charged on the canonical evaluation.
-/
namespace FormalProof4FHE.HasteBoots.HayateOutcome

open HayateClean (Work)
open HayateIntegrity (Decision)
open HayateCoherent (Sound)
open HayateCircuit (Claim)
open HayateSecurity (fails)
open HayateRandomTape (Table)
open HayateReversible (Circuit Event probability mono split)
open HayateJoint (observe breach)
open HayateWired (Submission)
open Protocol13NoPowSecurity (GoldPbsOutput)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

abbrev Output (D X R A : Type) := Table D X → Work D X R → A

variable {D X R : Type} {k i o : ℕ} (a : Decision D X (Work D X R) k)
    (c : Output D X R (Claim k)) (verify : Event D X R)

def accept : Event D X R := observe a.accept

def matchesClaim : Event D X R := fun t z =>
  accept a t z ∧ a.claim (fun d => t (.inl d)) z = c t z

def gap : Event D X R := fun t z => verify t z ∧ ¬ matchesClaim a c t z

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (p : Circuit D X R) (q : ℕ)

theorem transfer :
    probability p q (fun t z => verify t z ∧ fails (c t z)) ≤
      probability p q (gap a c verify) + probability p q (breach a) := by
  apply split
  rintro t z ⟨ok,bad⟩
  by_cases pass : matchesClaim a c t z
  · exact .inr ⟨pass.1,pass.2.symm ▸ bad⟩
  exact .inl ⟨ok,pass⟩

theorem budget (h : Sound a p q) {cost : ℝ} (e : cost ≤ 7/2^131) :
    cost + probability p q (breach a) ≤ 1/2^128 :=
  (add_le_add e h.2.2).trans (by norm_num)

theorem pq128 (h : Sound a p q) (e : probability p q (gap a c verify) ≤ 7/2^131) :
    probability p q (fun t z => verify t z ∧ fails (c t z)) ≤ 1/2^128 :=
  (transfer a c verify p q).trans (budget a p q h e)

variable (x : Output D X R (Submission i k o))

def wired : Event D X R := fun t z =>
  matchesClaim a (fun f v => (x f v).batch) t z ∧ (x t z).matched

theorem wires :
    probability p q (fun t z => wired a x t z ∧ (x t z).breach) ≤ probability p q (breach a) := by
  apply mono
  rintro t z ⟨⟨⟨ok,eq⟩,matched⟩,bad⟩
  exact ⟨ok,eq.symm ▸ (x t z).breach_failure matched bad⟩

theorem integrity (h : Sound a p q) :
    probability p q (fun t z => wired a x t z ∧ (x t z).breach) ≤ 1/2^131 :=
  (wires a p q x).trans h.2.2

def outside : Event D X R := fun t z => verify t z ∧ ¬ wired a x t z

variable (plain : Output D X R ((Fin o → GoldPbsOutput) → Prop))

def honest : Event D X R := fun t z => ¬ plain t z (x t z).canonical

def failed : Event D X R := fun t z =>
  verify t z ∧ ((x t z).breach ∨ ¬ plain t z (x t z).outputs)

theorem total :
    probability p q (failed verify x plain) ≤
      probability p q (outside a verify x) + probability p q (honest x plain) +
      probability p q (breach a) := by
  refine (split p q (fun t z => outside a verify x t z ∨ honest x plain t z)
    (fun t z => wired a x t z ∧ (x t z).breach) ?_).trans
    (add_le_add (split p q _ _ fun _ _ h => h) (wires a p q x))
  rintro t z ⟨ok,bad⟩
  by_cases pass : wired a x t z
  · by_cases wrong : (x t z).breach
    · exact .inr ⟨pass,wrong⟩
    have eq : (x t z).outputs = (x t z).canonical :=
      by_contra fun ne => wrong (.inl (.inr ne))
    exact .inl (.inr (fun yes => bad.elim wrong (fun no => no (eq.symm ▸ yes))))
  exact .inl (.inl ⟨ok,pass⟩)

theorem wired_pq128 (h : Sound a p q)
    (e : probability p q (outside a verify x) + probability p q (honest x plain) ≤ 7/2^131) :
    probability p q (failed verify x plain) ≤ 1/2^128 :=
  (total a verify p q x plain).trans (budget a p q h e)

end
end FormalProof4FHE.HasteBoots.HayateOutcome
