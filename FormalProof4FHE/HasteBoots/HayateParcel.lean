module
public import FormalProof4FHE.HasteBoots.HayateFill
public import FormalProof4FHE.HasteBoots.HayatePins
public import FormalProof4FHE.HasteBoots.HayateFrontCheck
public import FormalProof4FHE.HasteBoots.HayateRebase
public import FormalProof4FHE.HasteBoots.HayateRepeatedWord

@[expose] public section
/-!
# One check on a partial log suffices for the packet and its pins
-/
namespace FormalProof4FHE.HasteBoots.HayateParcel

open HayateProfiles (Tape)
open HayateAffine (Public pinnedRows)
open HayateStagePrefix (Format)
open HayateCommitted (Packet)
open HayateAuthenticated (Main Key)
open HayateRebase (shift)
open HayateDatabase (Probe)
open HayateTerminal (first second)
open WhirCacheAgreement (Extends)
open WhirMultiProof (Cache Collision)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 21000

variable {d r g : ℕ} {bs : List Bool} {prof : Protocol16BlowupProfile}

structure Parcel (fmt : Format d r bs) where
  sent : Packet d r bs
  found : Cache → Packet d r bs
  tag : Fin r → HayateRepeatedWord.Label
  same : ∀ i j, tag i = tag j → ∀ db, (found db).stage.ys i = (found db).stage.ys j
  supply : Probe fmt.Packet HayateInstructions.words
  pins : Public r → Cache → Prop
  filled : ∀ final, fmt.stage (supply.read final) = (found final).stage
  batch : ∀ final, shift (found final).stage sent.stage = (found final).stage
  paths : ∀ {old final}, Extends old final → ∀ l, sent.check.verify old l →
    (found final).check.verify final l
  publicRows : ∀ {old final}, Extends old final → ¬ Collision final →
    ∀ l, sent.check.verify old l → ∀ pub, pins pub old →
      pinnedRows d pub (found final).stage.code (found final).stage.ys

variable {fmt : Format d r bs} {j n : ℕ}
    {a : HayateRegistry.Registry r d g j n} {x : HayateCubic.Point (n+1)}

/-- Only the commitment, table height and local row index are compared. -/
def Parcel.located (t : Parcel fmt) (w : HayateRegistry.Registry.View a bs x) :=
  ∀ i, t.tag (w.stage.batch.req.addr (w.pull i).slot) = t.tag (a.addr i)

theorem Parcel.addresses (t : Parcel fmt) (w : HayateRegistry.Registry.View a bs x)
    (h : t.located w) (db : Cache) : w.addresses (t.found db).stage :=
  fun i => t.same _ _ (h i) db

variable (m : Main prof r) (v : Key prof g) (size : r ≤ 138*1024+192) (small : g ≤ 1024)

def main : Parcel (HayateStagePrefix.main prof r) where
  sent := HayateCommitted.main m
  found final := HayateCommitted.main (first final m)
  tag := HayateRepeatedWord.tag m.source
  same i j h db := HayateRepeatedWord.final m.source db i j h
  supply := HayateFill.main m v size small
  pins := HayatePins.Confirmed m.blocks (HayatePcs.mainCode prof)
  filled := HayateFill.primary m v size small
  batch _ := rfl
  paths le := HayateReopen.main le m
  publicRows le free l pass pub h := by
    obtain ⟨ix,ok⟩ := HayateFrontCheck.main m _ l pass
    exact HayatePins.pinned m.blocks _ pub le free ok h

def key : Parcel (HayateStagePrefix.key prof small) where
  sent := HayateCommitted.key small v
  found final := HayateCommitted.key small (second final v)
  tag := HayateRepeatedWord.tag v.source
  same i j h db := HayateRepeatedWord.final v.source db i j h
  supply := HayateFill.key m v size small
  pins := HayatePins.Confirmed v.blocks (HayateKey.code prof)
  filled := HayateFill.secondary m v size small
  batch _ := rfl
  paths le := HayateReopen.key le v small
  publicRows le free l pass pub h := by
    obtain ⟨ix,ok⟩ := HayateFrontCheck.key v small _ l pass
    exact HayatePins.pinned v.blocks _ pub le free ok h

end
end FormalProof4FHE.HasteBoots.HayateParcel
