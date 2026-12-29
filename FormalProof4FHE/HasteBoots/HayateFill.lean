module
public import FormalProof4FHE.HasteBoots.HayateTerminal
public import FormalProof4FHE.HasteBoots.HayateInstructions

@[expose] public section
/-!
# Filling the packet from a bounded probe

The proof messages are fixed. The probe supplies just the base
matrix and the words of the later WHIR commitments. In particular
the database cannot modify any of the submitted replies.
-/
namespace FormalProof4FHE.HasteBoots.HayateFill

open HayateReadout (Rotation Switch)
open HayateInstructions (words)
open HayateAuthenticated (Main Key)
open HayateStagePrefix (Format)
open HayateSuffix (frame dimensions target)
open HayateDatabase (Probe)
open HayateTerminal (first second)
open WhirMultiProof (Cache)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

variable {prof : Protocol16BlowupProfile} {r g : ℕ} (m : Main prof r) (v : Key prof g)
    (size : r ≤ 138*1024+192) (small : g ≤ 1024)

def rotation (xs : Rotation prof r) : (HayateStagePrefix.main prof r).Packet :=
  ⟨m.size,xs.1,m.batch,m.replies,m.y,
    .next { frame m.inner (dimensions prof).1 m.tail.first with word := xs.2.1 } m.tail.a
      (.next { frame m.inner (dimensions prof).2.1 m.tail.second with word := xs.2.2.1 } m.tail.b
        (.last { frame m.inner (dimensions prof).2.2.1 m.tail.third with word := xs.2.2.2 }
          (target m.tail.poly)))⟩

def switching (xs : Switch prof g) : (HayateStagePrefix.key prof small).Packet :=
  ⟨v.size,xs.1,v.batch,v.y,
    .next { frame v.source.layout.ctx (dimensions prof).2.2.2.1 v.tail.first with
      word := xs.2.1 } v.tail.a
      (.last { frame v.source.layout.ctx (dimensions prof).2.2.2.2 v.tail.second with
        word := xs.2.2 } (target v.tail.poly))⟩

include size small in
theorem capacity :
    m.source.count * 2^22 + (2^22 + (2^22 + 2^22)) +
      (v.source.count * 2^22 + (2^22 + 2^22)) ≤ words := by
  have h := HayateDeclarations.count _ m.blocks
  rw [HayateDeclarations.keyCount v.source]
  unfold words
  omega

def packets : Probe (Rotation prof r × Switch prof g) words :=
  ((HayateReadout.rotation prof m.source.layout m.source.size m.inner m.tail.first.tree.root
    m.tail.second.tree.root m.tail.third.tree.root).pair
    (HayateReadout.switching prof v.source.layout v.source.size v.tail.first.tree.root
      v.tail.second.tree.root)).weaken (capacity m v size small)

def main : Probe (HayateStagePrefix.main prof r).Packet words :=
  (packets m v size small).map fun w => rotation m w.1

def key : Probe (HayateStagePrefix.key prof small).Packet words :=
  (packets m v size small).map fun w => switching v small w.2

theorem primary (d : Cache) :
    (HayateStagePrefix.main prof r).stage ((main m v size small).read d) =
      (first d m).stage := rfl

theorem secondary (d : Cache) :
    (HayateStagePrefix.key prof small).stage ((key m v size small).read d) =
      (second d v).stage small := rfl

end
end FormalProof4FHE.HasteBoots.HayateFill
