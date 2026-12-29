module
public import FormalProof4FHE.HasteBoots.HayateInspection

@[expose] public section
/-!
# The local inspection supplies both role checks

The same packet, claim and actual digest cache enter both checks.
A fixed announcement format gives pairwise agreement by comparing
the two instances of its binding property at the recovered page.
-/
namespace FormalProof4FHE.HasteBoots.HayateInspection

open InputIndexedOracle (Input World)
open HayateByteDomain (D left)
open HayateXofReader (Verifier run old)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema)
open HayateParcel (Parcel)
open HayatePublication (Policy posted valid)
open HayateOnce (Proof)
open HayateObserved (Packet)
open HayateClean (Work)
open HayateCalls (names tape)
open HayateArchive (State Book calls table cache ids tapes flagged capture boot book)
open WhirMultiProof (Collision)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

open HayateConformance (Conforms Valid)
open HayateTranscriptCheck (Collection)
open HayateRoleHistory (equations raw)
open HayatePublication (agreement)
open HayateActual (Ordered traces)

variable {m k r : ℕ} {S P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Seen v} {u' : Seen w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    {rot : Schema cert u (HayateStagePrefix.main prof r)}
    {sw : Schema cert' u' (HayateStagePrefix.key prof small)}
    (first : Policy rot) (second : Policy sw)
    (domain : 34 ≤ m) (out : Packet S P P' prof r k)
    {B : Type}
    (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)

abbrev casesOf := TestCase size small first second domain out verifier steps init verify

def runs :=
  traces (bill v) (bill w) (capture verifier) steps (boot init)
    (accept size small first second domain out verify) (report out)
    (decoded size small first second domain out verifier steps init verify)

theorem both (x : casesOf size small first second domain out verifier steps init verify) :
    let c := runs size small first second domain out verifier steps init verify
    let a := names domain 0 (bill v) (S := State m S)
    let b := names domain (bill v).length (bill w) (S := State m S)
    let t := HayateTranscriptCheck.first size small c
    let t' := HayateTranscriptCheck.second size small c
    let z := c.state x
    let claim := (report out z.1).1
    let m₁ := fun y => (c.proof y).rotation
    let m₂ := fun y => (c.proof y).switching
    (equations (cert := cert) c.toRuns t m₁ a x claim ∧
      posted first (t x) (m₁ x) (raw c.toRuns a x) (c.log x) (left m ∘ a z)) ∧
    (equations (cert := cert') c.toRuns t' m₂ b x claim ∧
      posted second (t' x) (m₂ x) (raw c.toRuns b x) (c.log x) (left m ∘ b z)) := by
  obtain ⟨len,y,e,ok⟩ := ordinary size small first second domain out verifier steps init verify x
  let c := runs size small first second domain out verifier steps init verify
  have eq : (out (HayateArchive.result verifier x.world (init x.z) steps).1).2 = some (c.proof x) :=
    HayateActual.proof _ _ _ _ _ _ (report out)
      (decoded size small first second domain out verifier steps init verify) x
  obtain rfl := Option.some.inj (e.symm.trans eq)
  change (calls (book verifier x.world (init x.z) steps)).length = _ at len
  exact ⟨read first _ _ _ domain 0 verifier x.world (init x.z) steps (by rw [len]; omega) ok.1,
    read second _ _ _ domain (bill v).length verifier x.world (init x.z) steps len.ge ok.2⟩

theorem certified :
    Valid size small rot sw domain (report out) (capture verifier) steps (boot init)
      (accept size small first second domain out verify)
      (decoded size small first second domain out verifier steps init verify) := by
  have h := both size small first second domain out verifier steps init verify
  exact ⟨agreement rot first _ _ _ _ (fun x => (h x).1.2) (fun x => (h x).1.1.2.2.1),
    agreement sw second _ _ _ _ (fun x => (h x).2.2) (fun x => (h x).2.1.2.2.1),
    fun x => ⟨(h x).1.1,(h x).2.1⟩⟩

def histories :=
  ∀ y z, verify (run verifier y (init z) steps) →
    let db := old (capture verifier) y (boot init z) steps
    ¬ Collision db → HayateChronology.Seen db ((tape verifier y (init z) steps).map (left m))

variable (finite : HayateFinitePath.Reads verifier steps init verify)
    (linked : histories verifier steps init verify)

include linked in
theorem ordered :
    Ordered (bill v) (bill w) (capture verifier) steps (boot init)
      (accept size small first second domain out verify) := by
  intro x
  have len := (ordinary size small first second domain out verifier steps init verify x).1
  change (calls (book verifier x.world (init x.z) steps)).length = _ at len
  rw [HayateArchive.list] at len
  have h : verify (run verifier x.world (init x.z) steps) := by
    rw [← HayateArchive.value]
    exact x.pass.1
  change (tape (capture verifier) x.world (init x.z,[]) steps).length = _ ∧
    HayateChronology.Seen _ ((tape (capture verifier) x.world (init x.z,[]) steps).map _)
  rw [HayateArchive.same]
  exact ⟨len,linked _ _ h x.free⟩

include finite linked in
theorem conforms :
    Conforms size small rot sw domain (report out) (capture verifier) steps (boot init)
      (accept size small first second domain out verify) := by
  refine ⟨HayateFinitePath.finishes _ _ _ _ _ ?_,
    ordered size small first second domain out verifier steps init verify linked,
    decoded size small first second domain out verifier steps init verify,
    certified size small first second domain out verifier steps init verify⟩
  intro y z pass
  apply HayateArchive.finite
  apply finite
  rw [← HayateArchive.value]
  exact pass.1

end
end FormalProof4FHE.HasteBoots.HayateInspection
