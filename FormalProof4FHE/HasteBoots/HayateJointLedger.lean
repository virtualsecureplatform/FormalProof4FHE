module
public import FormalProof4FHE.HasteBoots.HayateJointProbe
public import FormalProof4FHE.HasteBoots.HayateSwitchSupport

@[expose] public section
/-! A single measured cache for every reached opening with the same
visible challenge names. We retain the support and size of the cache,
so that the true random-function statement can use the same extractor
as the measured one. Access to both oracles may be interleaved. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire HayateDesign PublicCoin
open NativeRootMessage (Digest)
open Wire.Replay (Coins Names SetupTail Ledger)
open HayateDatabase (Probe cache)
open WhirMultiProof (Cache Collision)
open HayateProbeFinding (Rule)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

namespace ReplayJoint

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateAverage (mean)
open Wire.Replay (searchCost charge)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}

variable (enc : X ↪ Bytes) (parse : Parse) (rest : SetupTail)

def failed (a : Setup) (f : Coins) (names : Names) (d : Memory X) :=
  ∀ free : d.CollisionFree, charged parse a (Wire.Replay.frozen enc rest d free) f names

def mark (a : Setup) (names : V → Names) (i : Fin 25) :=
  rule parse a rest (fun v => names v i)

attribute [local irreducible] read probe

theorem mark_hit {names : V → Names} {f : Coins} {v : V} {d : Memory X}
    (hp : Dialogue.Protected 25 (Program a)) (bad : failed enc parse rest a f (names v) d)
    (free : d.CollisionFree) :
    ∃ i, Rule.hit enc (mark parse rest a names i) f (v,d) := by
  obtain ⟨i,hit⟩ := detects hp (bad free)
  refine ⟨i,(Rule.on_free enc _ _ _ free).mpr ?_⟩
  simp only [mark,rule,Probe.map]
  dsimp only [Wire.Replay.frozen,Registry.fromCache] at hit
  exact hit

variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : Wire.Replay.Joint X B)

def tracked (a : Setup) (names : Visible X B → Names) (f : Coins) (z : Space X B) :=
  failed enc parse rest a f (names z.1) z.2

theorem searched (names : Visible X B → Names) (hq : q ≤ 2 * (2^64+2^40)) :
    observed p q (fun f z => ∃ i, Rule.hit enc (mark parse rest a names i) f z) ≤ searchCost q := by
  refine (HayateExceptions.any p q (fun i => Rule.hit enc (mark parse rest a names i))).trans ?_
  have h (i : Fin 25) : observed p q (Rule.hit enc (mark parse rest a names i)) ≤
      HayateQueryCosts.mult q * (1 / (2:ℝ)^266) + 1 / (2:ℝ)^178 :=
    (Rule.find enc p _ hq (by positivity) (cheap parse a rest (fun v => names v i))).trans
      (HayateQueryCosts.one hq (by positivity))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,searchCost] using
    (sum_le_sum (s := univ) fun i _ => h i)

theorem measured (names : Visible X B → Names) (hq : q ≤ 2 * (2^64+2^40))
    (hp : Dialogue.Protected 25 (Program a)) :
    observed p q (tracked enc parse rest a names) ≤ searchCost q + 1 / (2:ℝ)^310 := by
  let hit := fun f z => ∃ i, Rule.hit enc (mark parse rest a names i) f z
  let clash := fun _ : Coins => HayateMeasurement.collision (X := X) (B := B)
  refine le_trans (b := observed p q (fun f z => hit f z ∨ clash f z)) ?_
    ((HayateExceptions.union p q hit clash).trans (add_le_add (searched enc parse rest p names hq)
      (HayateMeasurement.collisions enc p hq)))
  refine HayateAverage.mono fun f => HayateWave.mono ?_ _
  intro z hz
  by_cases free : z.2.CollisionFree
  · exact Or.inl (mark_hit enc parse rest hp hz free)
  · exact Or.inr free

variable (q : ℕ)

def supports (a : Setup) (out : Ledger X (Visible X B)) (f : Coins) (v : Visible X B) :=
  ∃ d : Memory X, seen (out.log f v) d ∧ d.size ≤ q ∧ (p.joint q).run f q (v,d) ≠ 0 ∧
    ¬failed enc parse rest a f (out.names v) d

def failure (a : Setup) (out : Ledger X (Visible X B)) :
    Transcript Digest Response X (Visible X B) where
  log := out.log
  cap := out.cap
  check f v := ¬supports enc parse rest p q a out f v

theorem supported (out : Ledger X (Visible X B)) (hq : q ≤ 2 * (2^64+2^40))
    (hp : Dialogue.Protected 25 (Program a)) :
    chance p q (failure enc parse rest p q a out).actual ≤ charge q := by
  refine (HayateLogTransfer.transfer p q _).trans (add_le_add_left ?_ _)
  refine le_trans ?_ (measured enc parse rest p out.names hq hp)
  refine HayateAverage.mono fun f => Wire.Replay.support_le fun z h nz => ?_
  have thin : z.2.size ≤ q := Nat.le_of_not_gt fun gt =>
    nz ((p.simulation f q q le_rfl).2 z gt)
  exact Classical.byContradiction fun ok => h.1 ⟨z.2,h.2,thin,nz,ok⟩

theorem protected_all : setupBound (fun a => Dialogue.Protected 25 (Program a)) :=
  setup_mono (random_setup standard) fun _ h w => extend_bound (h w) (by decide)

theorem cost (p : Setup → Wire.Replay.Joint X B) (parsers : Setup → Parse)
    (tails : Setup → SetupTail) (out : Setup → Ledger X (Visible X B))
    (hq : q ≤ 2 * (2^64+2^40)) :
    mean (fun a => chance (p a) q (failure enc (parsers a) (tails a) (p a) q a (out a)).actual) ≤
      6 / (2:ℝ)^268 + charge q :=
  Wire.Replay.average protected_all
    (by unfold Wire.Replay.charge searchCost HayateQueryCosts.mult overhead; positivity)
    _ (fun a => Wire.Replay.unit (p a) _)
    (fun a h => supported enc (parsers a) (tails a) (p a) q (out a) hq h)

theorem pq (p : Setup → Wire.Replay.Joint X B) (parsers : Setup → Parse)
    (tails : Setup → SetupTail) (out : Setup → Ledger X (Visible X B))
    (hq : q ≤ 2^64+2^40) :
    mean (fun a => chance (p a) q (failure enc (parsers a) (tails a) (p a) q a (out a)).actual) ≤
      1 / (2:ℝ)^131 :=
  (cost enc q p parsers tails out (by omega)).trans (Wire.Replay.ordinary hq)

theorem pq_double (p : Setup → Wire.Replay.Joint X B) (parsers : Setup → Parse)
    (tails : Setup → SetupTail) (out : Setup → Ledger X (Visible X B))
    (hq : q ≤ 2 * (2^64+2^40)) :
    mean (fun a => chance (p a) q (failure enc (parsers a) (tails a) (p a) q a (out a)).actual) ≤
      1 / (2:ℝ)^129 :=
  (cost enc q p parsers tails out hq).trans (Wire.Replay.double hq)

end ReplayJoint

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
