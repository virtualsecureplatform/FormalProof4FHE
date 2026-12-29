module
public import FormalProof4FHE.HasteBoots.HayateChildren

@[expose] public section
/-!
# Registered soundness on a single parent transcript

Both roles may use identically labelled child transcripts. The
second role continues from the whole earlier computation. We charge
seed equality, main-role errors and the key-role errors including
the cost of isolating an earlier address. An early main sampler
failure requires no key header. On paths entering the second role
the child seed headers are checked on that path.
-/
namespace FormalProof4FHE.HasteBoots.HayateSequential

open HayateProfiles (Tape)
open HayateOrder (Transcript)
open HayateCircuit (Claim)
open HayateSecurity (Event Check Sound pair)
open HayateHalting (Branch Stream batch single)
open HayateNative
open HayateChildren (Link)
open HayateOverlap (cap ready first second)
open HayateFiatShamir (success)
open HayateReplay (split_success)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

variable {D : Type} {W : QReg → Type} {ms ks : List Bool}
    {m : Transcript D W ms} {k : Transcript D W ks} {n g h : ℕ}

def joint (p : Link m k) (a : Branch D W (@Claim.main n)) (b : Branch D W (@Claim.key n)) :
    Check D W n := fun f l c =>
  p.repeated f l ∨ a.stop f l ∨ (p.matched f l ∧ (b.stop f l ∨ pair a.check b.check f l c))

theorem margin :
    ENNReal.ofReal (1/(2:ℝ)^380) + (cap + 4 * cap) ≤ ENNReal.ofReal (1/(2:ℝ)^132) := by
  unfold cap
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

variable [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)
include hq hQ qt qt'

theorem combine (p : Link m k) (a : Branch D W (@Claim.main n)) (b : Branch D W (@Claim.key n))
    (main : success I adv ρ a.loss ≤ cap)
    (key : success I adv ρ (fun f l => ready k.schedule f l ∧ b.loss f l) ≤ 4 * cap) :
    Sound I adv ρ (joint p a b) := by
  intro c
  let charged : Event D W := fun f l => a.loss f l ∨ (ready k.schedule f l ∧ b.loss f l)
  refine (split_success I adv ρ _ p.repeated charged ?_).trans
    ((add_le_add (HayateSeeds.two I adv ρ hq hQ qt qt' p.gkr p.pcs)
      ((split_success I adv ρ charged _ _ (fun _ _ h => h)).trans (add_le_add main key))).trans
        margin)
  rintro f l ⟨same|early|⟨matched,rest⟩,fail⟩
  · exact Or.inl same
  · exact Or.inr (Or.inl (a.halt f l early))
  rcases p.ready f l matched with same|ok
  · exact Or.inl same
  right
  rcases rest with late|⟨left,right⟩
  · exact Or.inr ⟨ok,b.halt f l late⟩
  by_cases lose : a.loss f l
  · exact Or.inl lose
  refine Or.inr ⟨ok,?_⟩
  by_contra safe
  exact HayateSecurity.no_failure (c f l) (a.safe f l _ left lose)
    (b.safe f l _ right safe) fail

theorem protocol16 (b : Batch) (main : Stream D W (fusedRole (g := g) b))
    (key : Stream D W (keyRole (g := h) b)) (p : Link main.transcript key.transcript)
    (causal : main.transcript.schedule.causal) :
    Sound I adv ρ (joint p (main.branch (HayateCircuit.fused b))
      (key.branch (HayateCircuit.switching b))) :=
  combine I adv ρ hq hQ qt qt' p _ _
    (first I adv ρ hq hQ qt qt' main (HayateCircuit.fused b) (batch b).1 causal)
    (second I adv ρ hq hQ qt qt' key (HayateCircuit.switching b) (batch b).2.2)

theorem protocol17 (b : Batch) (main : Stream D W (prefixRole (g := g) b))
    (key : Stream D W (keyRole (g := h) b)) (p : Link main.transcript key.transcript)
    (causal : main.transcript.schedule.causal) :
    Sound I adv ρ (joint p (main.branch (HayateCircuit.prefixLayout b))
      (key.branch (HayateCircuit.switching b))) :=
  combine I adv ρ hq hQ qt qt' p _ _
    (first I adv ρ hq hQ qt qt' main (HayateCircuit.prefixLayout b) (batch b).2.1 causal)
    (second I adv ρ hq hQ qt qt' key (HayateCircuit.switching b) (batch b).2.2)

theorem one16 (main : Stream D W (HayateSingle.fused (g := g)))
    (key : Stream D W (HayateSingle.switching (g := h)))
    (p : Link main.transcript key.transcript) (causal : main.transcript.schedule.causal) :
    Sound I adv ρ (joint p (main.branch HayateSingle.main16) (key.branch HayateSingle.key)) :=
  combine I adv ρ hq hQ qt qt' p _ _
    (first I adv ρ hq hQ qt qt' main HayateSingle.main16 single.1 causal)
    (second I adv ρ hq hQ qt qt' key HayateSingle.key single.2.2)

theorem one17 (main : Stream D W (HayateSingle.prefixed (g := g)))
    (key : Stream D W (HayateSingle.switching (g := h)))
    (p : Link main.transcript key.transcript) (causal : main.transcript.schedule.causal) :
    Sound I adv ρ (joint p (main.branch HayateSingle.main17) (key.branch HayateSingle.key)) :=
  combine I adv ρ hq hQ qt qt' p _ _
    (first I adv ρ hq hQ qt qt' main HayateSingle.main17 single.2.1 causal)
    (second I adv ρ hq hQ qt qt' key HayateSingle.key single.2.2)

end
end FormalProof4FHE.HasteBoots.HayateSequential
