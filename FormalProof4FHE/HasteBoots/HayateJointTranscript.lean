module
public import FormalProof4FHE.HasteBoots.HayateJointHeader
public import FormalProof4FHE.HasteBoots.HayateSwitchLength

@[expose] public section
/-! Recover joint public-coin addresses from the recorded hash chain.
The registered event includes the seed preimage, authenticated columns
and all reached frames. The prover chooses the proof and its digests. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire HayateDesign PublicCoin HayateFiatShamir
open NativeRootMessage (Digest)
open scoped ENNReal
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

variable {Y : Type} [Fintype Y] {a : Setup} {i : Fin 6}
    {s : Route (plan (E := Ext) liveRoots a i)} {bound : ℕ}
    (parse : Parse) (b : Registry) (f : Family Y a bound)

def inner (src : Source Y s) (u : Selected i bound) :
    Codec Metadata (atClaim src (f.draw u.1) u.2) :=
  Codec.draw [request 3 ((stage i).K.log2 * (stage i).samples)] rfl fun z =>
  Codec.send (Wire.Encoding.field 6 (by decide) flat flat_inj) fun r =>
    onFailure (¬success liveRoots a i u.2.1 (weights i u.2.2.1) u.2.2.2 z r) <| Codec.draw (r := (f.draw u.1).one) [request 7 (u.1.val+1)] (one_draw u.1 f.cap) fun β =>
      routeCode b src.coin s src.steps (state liveRoots a i u.2 z r β) 0

variable [NeZero bound]

def selectedCode (src : Source Y s) : Codec Metadata (selected f src) :=
  Codec.send (headerCode parse b i bound) (inner b f src)

def codec : (role : Bool) → Codec Metadata (branch f role)
  | false => selectedCode parse b f f.key
  | true => selectedCode parse b f f.main

def transcript {M : Type*} (metadata : M → Metadata) (play : M → (program f).Play) :
    (program f).Names Digest M :=
  b.names (k := branch f) (codec parse b f) metadata play

variable [DecidableEq Y] [AddCommGroup Y]

theorem registered_quantum (f : ∀ a : Setup, Family Y a bound)
    (reg : Setup → Registry) (adv : Setup → Adversary (Option Digest) Y)
    (metadata : ∀ a, (adv a).Leaf → Metadata)
    (play : ∀ a, (adv a).Leaf → (program (f a)).Play) :
    avg (fun a => (adv a).probability
      ((transcript parse (reg a) (f a) (metadata a) (play a)).event 23)) ≤
      ENNReal.ofReal (1 / (2:ℝ)^131) := by
  refine (setup_risk (random_setup f) _ (fun _ => Adversary.total_mass _ _) ?_).trans price_budget
  intro a ok
  exact ((transcript parse (reg a) (f a) (metadata a) (play a)).quantum
    (adv a).I (adv a).adv (adv a).ρ ok (by decide) (adv a).total (adv a).points).trans
      (adv a).cost

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
