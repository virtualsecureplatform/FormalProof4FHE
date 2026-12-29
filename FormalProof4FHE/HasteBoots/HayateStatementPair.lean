module
public import FormalProof4FHE.HasteBoots.HayateBookOrder
public import FormalProof4FHE.HasteBoots.HayateStatementAudit

@[expose] public section
/-!
# One byte-identical public statement for both proof segments

The two roles use different challenges and pages. The first public
payload and any direct rotation trailer seen earlier are still there
on the switching page, with the same bytes in the same occurrences.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementPair

open HayateLocations (Version)
open HayateStatementWords (Key)
open HayateStatementEvidence (Main Both Initial Final)
open HayateStatementReader (mainHeader keyHeader)
open HayateParentBytes (Primary Secondary direct firstBorrow lastBorrow)
open HayatePayload (parent atSlot)
open HayateSetupBytes (roots)
open HayateHistory (Page)
open HayateProfiles (Tape)
open HayateParameterLog (Parameters)
open HayateLoggedReader (rotationLog switchingLog mainOrder keyOrder)
open HayateDigestLog (logged)
open HayateCircuit (Claim)
open HayateBookOrder (retained)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {v : Version} {k : ℕ} {small : k ≤ 1024} {key : Key} {c : Claim k}
    {z w : Page} {params : Parameters} {e : ℕ} {db : Cache} {l r : List Tape}

theorem identical {x x' : Primary v k} (prior : parent z <+: parent w)
    (a : Main small key c z x) (b : Main small key c w x') :
    x = x' :=
  HayateParentBytes.main_once v k small _ _ _ (retained prior a.bytes) b.bytes

def Shared (v : Version) (small : k ≤ 1024) (key : Key) (c : Claim k)
    (z w : Page) (params : Parameters) (e : ℕ) (db : Cache) (l r : List Tape) :=
  parent z <+: parent w ∧
  ∃ (x : Primary v k) (y : Secondary v k), ∃ d d' ctx ctx',
    Main small key c z x ∧ Both small key c w x y ∧
    HayateFrameCheck.accept x y (fun i => (c.statement.inputs i,c.outputs i)) = true ∧
    (direct v k →
      atSlot (parent z) firstBorrow 0 = some ((roots 2 (by decide)).encode d) ∧
      atSlot (parent w) firstBorrow 0 = some ((roots 2 (by decide)).encode d) ∧
      atSlot (parent w) lastBorrow 0 = some ((roots 12 (by decide)).encode d')) ∧
    rotationLog (logged db) params e (mainHeader x d ctx) z ∧
    switchingLog (logged db) v params e (keyHeader y d' ctx') w ∧
    mainOrder e l small (mainHeader x d ctx) z ∧
    keyOrder e r small v (keyHeader y d' ctx') w ∧
    HayateStatementReader.rotation v k small key z l =
      some (mainHeader x d ctx,HayatePublicClaim.normal v c) ∧
    HayateStatementReader.switching v k small key w r =
      some (keyHeader y d' ctx',HayatePublicClaim.normal v c)

theorem shared (prior : parent z <+: parent w)
    (a : Initial v small key c z params e db l)
    (b : Final v small key c w params e db r) :
    Shared v small key c z w params e db l r := by
  obtain ⟨x,d,ctx,hx,late,_,log,ord,read⟩ := a
  obtain ⟨x',y,d',ctx',hy,tr,_,log',ord',read'⟩ := b
  obtain rfl := identical prior hx hy.toMain
  refine ⟨prior,x,y,d,d',ctx,ctx',hx,hy,HayateStatementEvidence.inputs _ _ _ _ hy,?_,
    log,log',ord,ord',read,read'⟩
  exact fun h => ⟨late h,retained prior (late h),tr h⟩

end
end FormalProof4FHE.HasteBoots.HayateStatementPair
