module
public import FormalProof4FHE.HasteBoots.HayateRustFixedCalls

@[expose] public section
/-!
# Selecting a tagged failure using just the completed public record
-/
namespace FormalProof4FHE.HasteBoots.HayateRustChoice

open InputIndexedOracle (Input World law)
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
open HayateConformance (Conforms)
open HayateInspection (included histories)
open HayateFinitePath (Reads)
open HayateArchive (result)
open HayateRustEnvelope (Event permit twice budget linked reads)
open HayateRustSelector (Detector)
open HayateRustFixedCalls (Labels Source)
open HayateHalting (Fits)
open HayateSecurity (fails)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {m : ℕ} {J S B : Type} (tag : Detector (D m) J) (idx : J)
variable {k r : ℕ} {P P' : Type} {prof : Protocol16BlowupProfile}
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
    (domain : 34 ≤ m)
    (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)


def Found (z : State m S) :=
  ∃ out : Packet S P P' prof r k, fails (out z.1).1 ∧
    included size small first second domain out z ∧
    ((out z.1).2 ≠ none → Labels tag idx (cache z.2) (calls z.2)
      ((bill v).length + (bill w).length))

local notation "valid" => Found tag idx size small first second domain

def choose (fallback : Claim k) : Packet (State m S) P P' prof r k := fun z =>
  if h : valid z then h.choose z.1 else (fallback,none)

local notation "picked" => choose tag idx size small first second domain

theorem selected (fallback : Claim k) (z : State m S) (h : valid z) :
    fails (picked fallback z).1 ∧
      included size small first second domain (picked fallback) (z,z.2) := by
  simpa only [HayateInspection.included,HayateInspection.complete,HayateInspection.packet,
    choose,dite_eq_left h] using And.intro h.choose_spec.1 h.choose_spec.2.1

theorem recognized (fallback : Claim k) (z : State m S) (given : (picked fallback z).2 ≠ none) :
    Labels tag idx (cache z.2) (calls z.2) ((bill v).length + (bill w).length) := by
  unfold choose at given
  split at given
  · next h => exact h.choose_spec.2.2 given
  exact (given rfl).elim

def breach (calls : ℕ) : Event m B := fun world x =>
  let z := result verifier world (init x) steps
  permit verify calls z ∧ valid z

variable [Fintype B] [DecidableEq B]

theorem secure (calls : ℕ) (limit : calls ≤ 2^40) (h₁ : Fits (bill v)) (h₂ : Fits (bill w))
    (read : Reads verifier steps init verify) (seen : histories verifier steps init verify) :
    Source tag idx (capture (capture verifier)) steps (boot (boot init)) calls
      (breach tag idx size small first second domain verifier steps init verify calls) := by
  by_cases present : ∃ world x,
      breach tag idx size small first second domain verifier steps init verify calls world x
  · obtain ⟨_,input,_,out,_⟩ := present
    let fallback := (out (init input)).1
    let selectedOut : Packet (State m S) P P' prof r k := picked fallback
    let accept := HayateInspection.accept size small first second domain selectedOut (permit verify calls)
    have cap := HayateQueryPq128.captured _ _ _ _ (budget verifier steps init verify calls)
      accept (fun _ h => h.1)
    have reader := reads verifier steps init verify calls read
    have ok := HayateInspection.conforms size small first second domain selectedOut
      (capture verifier) steps (boot init) (permit verify calls) reader
      (linked verifier steps init verify calls seen)
    have full := HayateRustFixedCalls.supported tag idx size small rot sw _ _ _ _ _ domain
      ok (by
        intro world z
        unfold boot
        rw [← HayateArchive.log,HayateArchive.same,HayateArchive.same,← HayateArchive.list,
          HayateQueryLog.captured]
        dsimp only [HayateInspection.report]
        intro _ given
        change (selectedOut (result (capture verifier) world (init z,[]) steps).1).2 ≠ none at given
        rw [HayateArchive.value] at given
        exact recognized tag idx size small first second domain fallback (result verifier world (init z) steps)
          given) h₁ h₂ calls cap limit
    refine full.mono ?_
    intro world x h
    unfold HayateFull.loss
    change let z := result (capture verifier) world (init x,[]) steps
           accept z ∧ fails (selectedOut z.1).1
    rw [twice]
    obtain ⟨failed,check⟩ := selected tag idx size small first second domain fallback _ h.2
    exact ⟨⟨h.1,check⟩,failed⟩
  exact HayateRustMenu.empty (fun world x h => present ⟨world,x,h⟩)
end
end FormalProof4FHE.HasteBoots.HayateRustChoice
