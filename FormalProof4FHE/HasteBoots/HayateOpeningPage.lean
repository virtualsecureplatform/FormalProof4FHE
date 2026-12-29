module
public import FormalProof4FHE.HasteBoots.HayateLeafCheck

@[expose] public section
/-!
# A page at the actual first opening request

Read from the address in the verifier's record. The entire lookup
protocol precedes the opening, so the two direct borrow frames are
already required, independent of the number of packed rounds.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpeningPage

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

section Role
variable {P X Y : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}

variable {w : ℕ} (spec : Fin (j+1) → Spec w) (lift : Bool)

open HayateLeafCheck (inspected)
variable {m : ℕ} (rule : Binding s f) (x : s.Source) (p : P) (claim : Claim k)
    (rdr : Book m) (domain : 34 ≤ m) (off : ℕ)


open HayateHistory (Page)
open HayateProfiles (Tape)
open WhirMultiProof (Cache)

def reached (v : P → Role r d g j n bs X Y xs ys) (rdr : Book m) (domain : 34 ≤ m)
    (off : ℕ) (z : Page) :=
  (read (left m (ids rdr domain off (bill v) ⟨_,HayateOpeningIndex.bound v⟩))).read
    (cache rdr) = some z

def previous (v : P → Role r d g j n bs X Y xs ys) (rdr : Book m) (domain : 34 ≤ m)
    (off : ℕ) :=
  (tapes rdr domain off (bill v)).take (beginAt xs j n ys)

theorem enough (v : P → Role r d g j n bs X Y xs ys) :
    2*(j+1) ≤ (previous v rdr domain off).length := by
  have len : (tapes rdr domain off (bill v)).length = (bill v).length :=
    by rw [tapes,List.length_ofFn]
  rw [previous,List.length_take,len,min_eq_left (HayateOpeningIndex.bound v).le]
  simp only [beginAt,HayateGkr.calls,List.length_append,List.length_replicate]
  omega

theorem at_opening (test : Cache → Claim k → Page → List Tape → Prop)
    (ok : inspected spec lift (rule.restrict test) x p claim rdr domain off) :
    ∃ z, reached v rdr domain off z ∧
      test (cache rdr) claim z (previous v rdr domain off) ∧
      Equations spec lift (v p) (tapes rdr domain off (bill v)) z := by
  obtain ⟨z,h,present,_,e⟩ := ok.2.2.2 ⟨_,HayateOpeningIndex.bound v⟩
  exact ⟨z,h,present.2,e rfl⟩

end Role
end
end FormalProof4FHE.HasteBoots.HayateOpeningPage
