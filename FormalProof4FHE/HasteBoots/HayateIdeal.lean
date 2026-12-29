module
public import FormalProof4FHE.HasteBoots.HayateMeasured

@[expose] public section
/-!
# Both HayateBoots layouts in the ideal byte-indexed world

The prover can make reversible queries to the full table. The
classical verifier uses actual bounded byte addresses. Its final
state names each challenge and supplies the compact proof. We
derive agreement of its hash log from its adaptive reads.
-/
namespace FormalProof4FHE.HasteBoots.HayateIdeal

open HayateByteDomain (D X right)
open HayateByteCalls (Verifier machine Parser)
open HayateClean (Work)
open HayateReversible (Circuit)
open HayateObserved (Packet check)
open HayateMeasured (Sound)
open HayateHalting (batch single)
open HayateNative (Batch Fused Prefixed Switching)
open HayateSchemas (fused prefixed switching single16 single17 singleKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

variable {n : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (p : Circuit (D n) (X n) B) (init : Work (D n) (X n) B → S)
    {q steps g h : ℕ} (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile)
include domain hq cap

theorem protocol16 (u : Batch)
    (a : Parser n S (HayateVisible.main16 (g := g) prof u))
    (b : Parser n S (HayateVisible.switching (g := h) prof u))
    (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Sound (check (right n) u.limits.2.1 u.size (fused prof u) (switching prof u)
      a.source.reader b.source.reader out) v steps p q init := by
  let _ := HayateByteDomain.populated domain
  apply HayateMeasured.sound
  exact HayateObserved.sound _ _ _ _ _ _ _ _ (machine v) steps p q init
    (batch u).1 (batch u).2.2 (Nat.add_le_add hq cap) cap

theorem protocol17 (u : Batch)
    (a : Parser n S (HayateVisible.main17 (g := g) prof u))
    (b : Parser n S (HayateVisible.switching (g := h) prof u))
    (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Sound (check (right n) u.limits.2.2 u.size (prefixed prof u) (switching prof u)
      a.source.reader b.source.reader out) v steps p q init := by
  let _ := HayateByteDomain.populated domain
  apply HayateMeasured.sound
  exact HayateObserved.sound _ _ _ _ _ _ _ _ (machine v) steps p q init
    (batch u).2.1 (batch u).2.2 (Nat.add_le_add hq cap) cap

theorem one16
    (a : Parser n S (HayateVisible.single16 (g := g) prof))
    (b : Parser n S (HayateVisible.singleKey (g := h) prof))
    (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Sound (check (right n) (by decide) (by decide) (single16 prof) (singleKey prof)
      a.source.reader b.source.reader out) v steps p q init := by
  let _ := HayateByteDomain.populated domain
  apply HayateMeasured.sound
  exact HayateObserved.sound _ _ _ _ _ _ _ _ (machine v) steps p q init
    single.1 single.2.2 (Nat.add_le_add hq cap) cap

theorem one17
    (a : Parser n S (HayateVisible.single17 (g := g) prof))
    (b : Parser n S (HayateVisible.singleKey (g := h) prof))
    (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Sound (check (right n) (by decide) (by decide) (single17 prof) (singleKey prof)
      a.source.reader b.source.reader out) v steps p q init := by
  let _ := HayateByteDomain.populated domain
  apply HayateMeasured.sound
  exact HayateObserved.sound _ _ _ _ _ _ _ _ (machine v) steps p q init
    single.2.1 single.2.2 (Nat.add_le_add hq cap) cap

end
end FormalProof4FHE.HasteBoots.HayateIdeal
