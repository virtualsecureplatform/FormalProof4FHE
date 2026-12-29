module
public import FormalProof4FHE.HasteBoots.HayateInteraction
public import FormalProof4FHE.HasteBoots.HayatePublic

@[expose] public section
/-!
# Interactive two-role verifier with public row checks

Each complete sequence of prover messages and verifier tapes determines
the two submitted roles. In particular the switching proof may depend
on the main opening. We use the same checks for both roles as in the
publicly registered byte-oracle experiment. At the end of a loss-free
interaction both recoveries supply the witness for one statement.
-/
namespace FormalProof4FHE.HasteBoots.HayateInteractive

open HayateInteraction (Game)
open HayateKnowledge (History)
open HayateRole (Role Result)
open HayateCircuit (Claim Reading)
open HayateExecution (bill)
open HayateCertified (Certificate)
open HayateHalting (Fits)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {M P X Y P' X' Y' : Type} {k r d g j n r' d' g' j' n' : ℕ}
    {bs xs ys bs' xs' ys' : List Bool}
    {v : P → Role r d g j n bs X Y xs ys}
    {w : P' → Role r' d' g' j' n' bs' X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    (a : Claim k → History M → P) (b : Claim k → History M → P')
    (left : Certificate main) (right : Certificate key)

def game : Game M (Result X Y j n × Result X' Y' j' n') k (bill v ++ bill w) where
  positive := by
    simp only [bill,HayateRole.calls,HayateGkr.calls,List.length_append,List.length_replicate]
    omega
  program c t := (v (a c t)).play.bind fun x => (w (b c t)).play.map fun y => (x,y)
  check c t z :=
    (v (a c t)).accepts z.1 ∧ (v (a c t)).linked z.1 ∧ left.verified (a c t) z.1 c ∧
    (w (b c t)).accepts z.2 ∧ (w (b c t)).linked z.2 ∧ right.verified (b c t) z.2 c

theorem recovers : (game a b left right).recovers := by
  intro c t z log safe run ok
  simp only [game] at run ok
  obtain ⟨x,hx,next⟩ := run.bind
  obtain ⟨y,hy,rfl⟩ := next.map
  obtain ⟨pass,link,reg,pass',link',reg'⟩ := ok
  exact c.faithful_of
    (main.recover _ _ _ (left.registered _ _ _ link reg)
      ((v (a c t)).recover x safe hx link pass))
    (key.recover _ _ _ (right.registered _ _ _ link' reg')
      ((w (b c t)).recover y safe hy link' pass'))

theorem rrbr (fixed : (game a b left right).bound) : (game a b left right).verifier.RRBR :=
  (game a b left right).rrbr fixed (recovers a b left right)

theorem rounds (h : Fits (bill v)) (h' : Fits (bill w)) :
    (game a b left right).verifier.rounds ≤ 2^19 := by
  change (bill v ++ bill w).length ≤ _
  rw [List.length_append]
  exact (Nat.add_le_add h.1 h'.1).trans (by decide)

end
end FormalProof4FHE.HasteBoots.HayateInteractive
