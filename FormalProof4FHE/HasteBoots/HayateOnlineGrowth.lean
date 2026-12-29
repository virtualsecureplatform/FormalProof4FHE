module
public import FormalProof4FHE.HasteBoots.HayateOnlineGuard
public import FormalProof4FHE.HasteBoots.HayateProofBook
public import FormalProof4FHE.HasteBoots.HayateReceiptGrowth
public import FormalProof4FHE.HasteBoots.HayateOpeningGrowth

@[expose] public section
/-!
# Proof-only role inspections

The reader of prover messages does not see the cache. The separate
receipt test is positive in the cache. A successful inverse digest
lookup is retained as long as distinct inputs do not collide.
-/
namespace FormalProof4FHE.HasteBoots.HayateOnlineGrowth

open HayateByteDomain (left)
open HayateNamed (aligned passes)
open HayateLookupRequests (Spec)
open HayateLeafPages (Equations Pages)
open HayateOpeningIndex (beginAt)
open HayateCommitted (suffix)
open HayateStage (mainBill keyBill)
open HayateArchive (Book State cache ids tapes flagged)
open HayateObserved (Packet)
open HayateClaimBinding (Binding)
open HayateHistory (read)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Collision)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update result)
open HayatePublication (Index)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents sent)
open HayateExecution (bill)
open HayateOnline (online)
open HayateProofBook (Part)
open WhirMultiProof (Cache)
open WhirCacheAgreement (Extends)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 19500

variable {P X Y : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}


def Keeps (rule : Binding s f) :=
  ∀ {old final : Cache}, Extends old final →
    ∀ {c z l}, rule.present old c z l → rule.present final c z l

theorem restrict (rule : Binding s f) (check : Cache → Claim k → Page → List Tape → Prop)
    (base : Keeps rule)
    (extra : ∀ {old final : Cache}, Extends old final →
      ∀ {c z l}, check old c z l → check final c z l) :
    Keeps (rule.restrict check) :=
  by
    intro old final le c z l h
    exact ⟨base le h.1,extra le h.2⟩

variable {w : ℕ} (spec : Fin (j+1) → Spec w) (lift : Bool)
    {m : ℕ} (rule : Binding s f) (x : s.Source) (p : P) (claim : Claim k)
    {short full : Book m} (domain : 34 ≤ m) (off : ℕ)

theorem role (same : Part short full) (free : ¬ Collision (cache full))
    (grow : Keeps rule)
    (opening : ∀ l, (s.wrap x).sent.check.verify (cache short) l →
      (s.wrap x).sent.check.verify (cache full) l)
    (ok : online spec lift rule x p claim short domain off) :
    online spec lift rule x p claim full domain off := by
  unfold online at ok ⊢
  rw [HayateProofBook.draws same,HayateProofBook.identifiers same] at ok
  obtain ⟨aligned,valid,pages⟩ := ok
  refine ⟨aligned,opening _ valid,fun i => ?_⟩
  obtain ⟨z,seen,present,parse,eq⟩ := pages i
  exact ⟨z,(read _).keeps same.hashes free seen,grow same.hashes present,parse,eq⟩

end
end FormalProof4FHE.HasteBoots.HayateOnlineGrowth
