module
public import FormalProof4FHE.HasteBoots.HayateSuffixEvents
public import FormalProof4FHE.HasteBoots.HayateCheckedPaths

@[expose] public section
/-!
# Integrity and omission bounds measured on the proof record

The acceptance test sees the retained verifier state and only
those calls made after setup. The probability of accepting outside
this test is also evaluated on that shorter record.
-/
namespace FormalProof4FHE.HasteBoots.HayateProofRecord

open InputIndexedOracle (World)
open HayateXofReader (Verifier)
open HayateFinitePath (Reads)
open HayateArchive (State book boot capture)
open HayateSuffixCapture (record trim)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateClean (Work)
open HayateFull (probability Integrity)
open HayateFullEvents (event Holds)
open HayateRemoveInspection (accepted gap)
open HayateCircuit (Claim)
open HayateExtractor (recover)
open HayateSecurity (fails)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 20000

variable {m l k : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier m S) (cut steps : ℕ) (p : Circuit m l B) (q : ℕ)
    (init : Work (D m) (X m) B → S) (verify : S → Prop) (test : State m S → Prop)

local notation "n" => (cut + steps)
local notation "machine" => record v cut
local notation "good" => (fun z : State m S => verify (Prod.fst z))
local notation "full" => test ∘ trim cut

def missing := event machine n p q (boot init) good (fun z => ¬ test z)

variable (count : ∀ world input, (book v world (init input) cut).length = cut)

include count in
theorem measured :
    missing v cut steps p q init verify test = gap v n p q init verify (full) :=
  HayateSuffixEvents.equal v cut steps p q init good (fun z => ¬ test z) count

omit [Fintype B] [DecidableEq B] in
include count in
theorem covered (ok : Holds machine n (boot init) good test) :
    Holds (capture v) n (boot init) good (full) := by
  intro world input
  have eq := HayateSuffixCapture.erase v cut world (init input) steps (count world input)
  have h := ok world input
  unfold HayateSuffixCapture.result at eq
  dsimp only [boot] at h
  rw [eq] at h
  exact h

variable (claim : S → Claim k)

local notation "extra" => missing v cut steps p q init verify test
local notation "mass" => probability v n p q init verify claim

structure Bound : Prop where
  reads : Reads machine n (boot init) good
  inspected : Integrity machine n p q (boot init) (accepted verify test) (claim ∘ Prod.fst)
  ordinary : Holds machine n (boot init) good test → Integrity v n p q init verify claim
  total : mass fails ≤ extra + 1/2^131 ∧
    mass (fun c => recover c = none) ≤ extra + 1/2^131
  pq128 : extra ≤ 7/2^131 →
    mass fails ≤ 1/2^128 ∧ mass (fun c => recover c = none) ≤ 1/2^128

theorem stricter (h : Bound v cut steps p q init verify test claim)
    (check : State m S → Prop) (sub : ∀ z, check z → test z) :
    Integrity machine n p q (boot init) (accepted verify check) (claim ∘ Prod.fst) :=
  HayateCheckedPaths.transfer machine n p q (boot init) good h.reads (claim ∘ Prod.fst)
    check test (fun _ _ _ => sub _) h.inspected

include count in
theorem bound (read : Reads v n init verify)
    (safe : Integrity (capture v) n p q (boot init) (accepted verify (full))
      (claim ∘ Prod.fst)) : Bound v cut steps p q init verify test claim := by
  refine ⟨HayateSuffixEvents.reads v cut n init verify read,?_,?_,?_,?_⟩
  · have eq := HayateSuffixCapture.mass v cut steps p q init (accepted verify test) claim
    exact ⟨(eq fails count).le.trans safe.1,
      (eq (fun c => recover c = none) count).le.trans safe.2⟩
  · intro ok
    exact HayateRemoveInspection.transfer v n p q init verify read _ claim safe
      (covered v cut steps init verify test count ok)
  · rw [measured _ _ _ _ _ _ _ _ count]
    exact HayateRemoveInspection.total v n p q init verify read _ claim safe
  rw [measured _ _ _ _ _ _ _ _ count]
  exact HayateRemoveInspection.pq128 v n p q init verify read _ claim safe

end
end FormalProof4FHE.HasteBoots.HayateProofRecord
