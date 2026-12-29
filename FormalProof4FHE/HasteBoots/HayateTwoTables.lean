module
public import FormalProof4FHE.HasteBoots.HayateLogGame
public import FormalProof4FHE.HasteBoots.HayateVisible

@[expose] public section
/-!
# PQ128 integrity for the two-table registered game

These instantiations use the public map checks, phase data and
committed opening formats of each layout. They cover all three
blowups. The layer budget includes the calls needed to record the
verifier's requests and their hash log.
-/
namespace FormalProof4FHE.HasteBoots.HayateTwoTables

open InputIndexedOracle (Input)
open HayateProfiles (Tape)
open HayateSide (Visible)
open HayateTwoOracles (Program)
open HayateRequests (Reader)
open HayateLogGame (Output Sound sound)
open HayateHalting (batch single)
open HayateNative (Batch)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {D X B : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] (enc : X ↪ Input) (p : Program D Tape X B)
    {q g h : ℕ} (hq : q ≤ 2 * (2^64+2^40)) (prof : Protocol16BlowupProfile)
include hq

theorem protocol16 (u : Batch)
    (a : Reader D (Visible X B) (HayateVisible.main16 (g := g) prof u))
    (b : Reader D (Visible X B) (HayateVisible.switching (g := h) prof u))
    (out : Output D (Visible X B) X prof u.rows16 u.gates) :
    Sound enc u.size (HayatePublic.fused u) (HayatePublic.switching u) a b out p q :=
  sound _ _ _ _ _ _ _ _ _ (batch u).1 (batch u).2.2 hq

theorem protocol17 (u : Batch)
    (a : Reader D (Visible X B) (HayateVisible.main17 (g := g) prof u))
    (b : Reader D (Visible X B) (HayateVisible.switching (g := h) prof u))
    (out : Output D (Visible X B) X prof u.rows17 u.gates) :
    Sound enc u.size (HayatePublic.prefixed u) (HayatePublic.switching u) a b out p q :=
  sound _ _ _ _ _ _ _ _ _ (batch u).2.1 (batch u).2.2 hq

theorem one16
    (a : Reader D (Visible X B) (HayateVisible.single16 (g := g) prof))
    (b : Reader D (Visible X B) (HayateVisible.singleKey (g := h) prof))
    (out : Output D (Visible X B) X prof 162 1) :
    Sound enc (by decide) HayatePublic.single16 HayatePublic.singleKey a b out p q :=
  sound _ _ _ _ _ _ _ _ _ single.1 single.2.2 hq

theorem one17
    (a : Reader D (Visible X B) (HayateVisible.single17 (g := g) prof))
    (b : Reader D (Visible X B) (HayateVisible.singleKey (g := h) prof))
    (out : Output D (Visible X B) X prof 156 1) :
    Sound enc (by decide) HayatePublic.single17 HayatePublic.singleKey a b out p q :=
  sound _ _ _ _ _ _ _ _ _ single.2.1 single.2.2 hq

end
end FormalProof4FHE.HasteBoots.HayateTwoTables
