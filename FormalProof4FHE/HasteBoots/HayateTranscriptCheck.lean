module
public import FormalProof4FHE.HasteBoots.HayateRoleHistory
public import FormalProof4FHE.HasteBoots.HayateExternal

@[expose] public section
/-!
# A check with no parser supplied by the verifier

A collection of transcripts indexes the prefixes on which the
phase data must agree. The verifier can restrict the collection
to the executions used to justify acceptance. One chronological
trace covers both roles. All opening checks are on the actual
verifier log.
-/
namespace FormalProof4FHE.HasteBoots.HayateTranscriptCheck

open InputIndexedOracle (Input)
open HayateByteDomain (D left)
open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema)
open HayateRoleHistory (Names Runs family publicData equations checks)
open HayateOnce (Proof)
open HayateObserved (Packet)
open WhirMultiProof (Cache Collision)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24500

variable {m k r : ℕ} {S G P P' : Type}
    {prof : Protocol16BlowupProfile}

structure Collection (m : ℕ) (S G P P' : Type) (prof : Protocol16BlowupProfile) (r k : ℕ)
    extends Runs m S G where
  proof : G → Proof P P' prof r k

def interrupted {bs : List Bool} (names : Names m S bs) (f : D m → Tape) (z : S) :=
  ∃ i : Fin bs.length, let x := names z i
    HayateStops.stop
      (HayateQuantumFold.scalar (HayateByteReader.oracle (left m)
        (HayateRequests.Reader.blank f x) (HayateByteReader.prior (left m x)))) (f x)

variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Seen v} {u' : Seen w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (rot : Schema cert u (HayateStagePrefix.main prof r))
    (sw : Schema cert' u' (HayateStagePrefix.key prof small))
    (a : Names m S (bill v)) (b : Names m S (bill w))
    (c : Collection m S G P P' prof r k)

def first (z : G) := HayateParcel.main (c.proof z).main (c.proof z).key size small
def second (z : G) := HayateParcel.key (c.proof z).main (c.proof z).key size small
def rotation := family rot c.toRuns (first size small c) (fun z => (c.proof z).rotation) a
def switching := family sw c.toRuns (second size small c) (fun z => (c.proof z).switching) b

def ordered := ∀ z, HayateChronology.Seen (c.log z)
  (List.ofFn (left m ∘ a (c.state z)) ++ List.ofFn (left m ∘ b (c.state z)))

def uniform := ordered a b c ∧
  publicData rot c.toRuns (first size small c) (fun z => (c.proof z).rotation) a ∧
  publicData sw c.toRuns (second size small c) (fun z => (c.proof z).switching) b

variable (out : Packet S P P' prof r k)

def complete (z : G) :=
  let state := c.state z
  (out state).2 = some (c.proof z) ∧
    equations (cert := cert) c.toRuns (first size small c) (fun y => (c.proof y).rotation)
      a z (out state).1 ∧
    equations (cert := cert') c.toRuns (second size small c) (fun y => (c.proof y).switching)
      b z (out state).1

def accepted (f : D m → Tape) (s : S) (old : Cache) :=
  interrupted a f s ∨ interrupted b f s ∨ Collision old ∨
    ∃ z, c.tape z = f ∧ c.state z = s ∧ c.log z = old ∧
      complete (cert := cert) (cert' := cert') size small a b c out z

def check := HayateObserved.check (HayateByteDomain.right m) size small rot sw
  (rotation size small rot a c).reader (switching size small sw b c).reader out

theorem included (ok : uniform size small rot sw a b c)
    (t : HayateRandomTape.Table (D m) (HayateByteDomain.X m))
    (z : HayateJournal.State (HayateByteDomain.X m) S)
    (pass : accepted (cert := cert) (cert' := cert') size small a b c out
      (HayateJournal.tape t) z.1
      (HayateDatabase.cache (HayateByteDomain.right m) (HayateRecheck.table (HayateJournal.trim z.2)))) :
    (check size small rot sw a b c out).accept t z := by
  rcases pass with x|y|collision|⟨q,tape,state,log,proof,one,two⟩
  · exact .inl (.inl x)
  · exact .inl (.inr y)
  · exact .inr (.inl collision)
  have h₁ : HayateRoleHistory.trace c.toRuns a := by
    intro i
    refine ⟨[],List.ofFn (left m ∘ b (c.state i)),?_⟩
    exact ok.1 i
  have h₂ : HayateRoleHistory.trace c.toRuns b := by
    intro i
    refine ⟨List.ofFn (left m ∘ a (c.state i)),[],?_⟩
    rw [List.append_nil]
    exact ok.1 i
  have hm := checks _ _ _ _ _ ok.2.1 h₁ _ _ one
  have hk := checks _ _ _ _ _ ok.2.2 h₂ _ _ two
  rw [state] at proof
  refine .inr (.inr ⟨c.proof q,proof,?_,?_⟩)
  · rw [tape,state,log] at hm
    exact hm
  rw [tape,state,log] at hk
  exact hk

end
end FormalProof4FHE.HasteBoots.HayateTranscriptCheck
