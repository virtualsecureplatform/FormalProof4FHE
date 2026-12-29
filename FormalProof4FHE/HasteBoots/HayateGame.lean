module
public import FormalProof4FHE.HasteBoots.HayateSchemas
public import FormalProof4FHE.HasteBoots.HayateCoherent

@[expose] public section
/-!
# PQ128 integrity for the two named, compact verifiers

The bound covers all blowups, one gate and batches of up to 1024
gates. Both roles share one tape-valued random function. A
reversible query can mix both address classes. A matching name denotes
the delayed phase label, including its raw prefix.
-/
namespace FormalProof4FHE.HasteBoots.HayateGame

open InputIndexedOracle (Input)
open HayateClean (Work)
open HayateReversible (Circuit)
open HayateRequests (Reader)
open HayateOnce (Output verifier)
open HayateCoherent (Sound sound)
open HayateHalting (batch single)
open HayateNative (Batch Fused Prefixed Switching)
open HayateSchemas (fused prefixed switching single16 single17 singleKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

variable {D X B : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] [Nonempty D] [Nonempty X] (enc : X ↪ Input) (p : Circuit D X B)
    {q g h : ℕ} (hq : q ≤ 2^64+2^40) (prof : Protocol16BlowupProfile)
include hq

theorem protocol16 (u : Batch)
    (a : Reader D (Work D X B) (HayateVisible.main16 (g := g) prof u))
    (b : Reader D (Work D X B) (HayateVisible.switching (g := h) prof u))
    (out : Output D (Work D X B) X (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Sound (verifier enc u.limits.2.1 u.size (fused prof u) (switching prof u) a b out) p q :=
  sound _ _ _ _ _ _ _ _ _ (batch u).1 (batch u).2.2 hq

theorem protocol17 (u : Batch)
    (a : Reader D (Work D X B) (HayateVisible.main17 (g := g) prof u))
    (b : Reader D (Work D X B) (HayateVisible.switching (g := h) prof u))
    (out : Output D (Work D X B) X (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Sound (verifier enc u.limits.2.2 u.size (prefixed prof u) (switching prof u) a b out) p q :=
  sound _ _ _ _ _ _ _ _ _ (batch u).2.1 (batch u).2.2 hq

theorem one16
    (a : Reader D (Work D X B) (HayateVisible.single16 (g := g) prof))
    (b : Reader D (Work D X B) (HayateVisible.singleKey (g := h) prof))
    (out : Output D (Work D X B) X (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Sound (verifier enc (by decide) (by decide) (single16 prof) (singleKey prof) a b out) p q :=
  sound _ _ _ _ _ _ _ _ _ single.1 single.2.2 hq

theorem one17
    (a : Reader D (Work D X B) (HayateVisible.single17 (g := g) prof))
    (b : Reader D (Work D X B) (HayateVisible.singleKey (g := h) prof))
    (out : Output D (Work D X B) X (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Sound (verifier enc (by decide) (by decide) (single17 prof) (singleKey prof) a b out) p q :=
  sound _ _ _ _ _ _ _ _ _ single.2.1 single.2.2 hq

end
end FormalProof4FHE.HasteBoots.HayateGame
