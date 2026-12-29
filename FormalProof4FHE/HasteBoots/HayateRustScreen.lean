module
public import FormalProof4FHE.HasteBoots.HayateRustPrices
public import FormalProof4FHE.HasteBoots.HayateObserved

@[expose] public section
/-!
# A single recorded decision for a family of verifiers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustScreen

open InputIndexedOracle (Input)
open HayateSide (Visible Space Memory bound)
open HayateDatabase (Probe cache)
open HayateFollow (Decoder follow constant)
open HayateTwoOracles (Program)
open HayateLogTransfer (observed)
open HayateFinding (rate)
open HayateProbeFinding (Rule)
open Quantum Finset
open HayateRustSelector (Detector)
open HayateExceptions (Tests loss)
open HayateHalting (Fits)
open HayateVerifier (wide wide_count)
open HayateQueryCosts (stop)
open HayateQueryCosts (mult one)
open HayateRustPanel (Slot fee fee_pos Panel)
open HayateConsistency (overhead)
open HayateRustPrices (early late charged combined role)
open HayateConsistency (seen)
open HayateLogTransfer (Transcript chance)
open HayateJournal (State trim)
open HayateProfiles (Tape)
open WhirMultiProof (Cache)
open HayateRecheck (table extends_log)
open HayateMeasurement (collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {D X B J S V : Type} [DecidableEq D]
def push (project : V → S) (r : Rule D Tape S) : Rule D Tape V where
  name z := r.name (project z)
  read := r.read
  fixed := r.fixed

def pull (p : Panel D Tape S) (project : V → S) : Panel D Tape V where
  bill := p.bill
  tests := {
    interrupt := fun i => push project (p.tests.interrupt i)
    test := fun i => push project (p.tests.test i)
    few := p.tests.few
    price := p.tests.price }
  fits := p.fits

def Tagged (which : Detector D J) (j : J) (r : Panel D Tape S) (z : S) (db : Cache) :=
  ∀ i, (which ((r.tests.test i).name z)).read db = some j

variable [DecidableEq X] (enc : X ↪ Input) (which : Detector D J)

/-- A branch's evidence can be transported to every collision-free
memory containing the journal. Interruption needs no branch tag. -/
structure Branch (S : Type) (j : J) where
  main : Panel D Tape S
  key : Panel D Tape S
  check : (D → Tape) → State X S → Prop
  covers : ∀ {B : Type} (project : Visible X B → State X S)
      (f : D → Tape) (z : Space X B),
    check f (project z.1) → seen (trim (project z.1).2) z.2 → z.2.CollisionFree →
    let a := pull main (Prod.fst ∘ project)
    let b := pull key (Prod.fst ∘ project)
    early enc a f z ∨ early enc b f z ∨
      (Tagged which j a z.1 (cache enc z.2) ∧ loss enc a.tests f z) ∨
      (Tagged which j b z.1 (cache enc z.2) ∧ loss enc b.tests f z)

variable (pick : S → J) (menu : ∀ j, Branch enc which S j)

def message (project : V → State X S) : Transcript D Tape X V where
  log _ z := trim (project z).2
  check f z := (menu (pick (project z).1)).check f (project z)
  cap _ _ := HayateJournal.bounded _

variable [Nonempty D]

omit [DecidableEq X] in
theorem charge (select : Visible X B → J) (r : J → Panel D Tape (Visible X B))
    (j : J) (f : D → Tape) (z : Space X B) (same : select z.1 = j)
    (free : z.2.CollisionFree) (tag : Tagged which j (r j) z.1 (cache enc z.2))
    (failed : loss enc (r j).tests f z) : charged enc select which r f z := by
  obtain ⟨i,stop | hit⟩ := failed
  · exact .inl ⟨j,i,stop⟩
  right
  refine ⟨(r j).number i,HayateRustSelector.at_selected _ _ _ _ _ _ free _ same ?_ ?_⟩
  · rw [Panel.actual]
    exact tag i
  rw [Panel.actual]
  exact hit

variable [Fintype J] (project : Visible X B → State X S)

def route (z : Visible X B) := pick (project z).1
def left (j : J) := pull (menu j).main (Prod.fst ∘ project)
def right (j : J) := pull (menu j).key (Prod.fst ∘ project)

omit [Fintype J] in
theorem either (f : D → Tape) (z : Space X B)
    (h : (message enc which pick menu project).simulated f z) (free : z.2.CollisionFree) :
    charged enc (route pick project) which (left enc which menu project) f z ∨
    charged enc (route pick project) which (right enc which menu project) f z := by
  let j := route pick project z.1
  rcases (menu j).covers project f z h.1 h.2 free with h | h | ⟨tag,failed⟩ | ⟨tag,failed⟩
  · exact .inl (.inl ⟨j,h⟩)
  · exact .inr (.inl ⟨j,h⟩)
  · exact .inl (charge enc which _ (left enc which menu project) _ f z rfl free tag failed)
  exact .inr (charge enc which _ (right enc which menu project) _ f z rfl free tag failed)

variable [Fintype D] [Fintype X] [Fintype B] [DecidableEq B] (a : Program D Tape X B) {q : ℕ}

theorem both (hq : q ≤ 2 * (2^64+2^40)) (size : Fintype.card J ≤ 2048) :
    chance a q (message enc which pick menu project).actual ≤ combined q := by
  let bad := fun _ : D → Tape => (collision (X := X) (B := B))
  let main := charged enc (route pick project) which (left enc which menu project)
  let key := charged enc (route pick project) which (right enc which menu project)
  let both := fun f z => main f z ∨ key f z
  have sub : observed a q (message enc which pick menu project).simulated ≤
      observed a q (fun f z => both f z ∨ bad f z) := by
    refine HayateAverage.mono (fun f => HayateWave.mono ?_ _)
    intro z ok
    by_cases free : z.2.CollisionFree
    · exact .inl (either enc which pick menu project f z ok free)
    exact .inr free
  have le : observed a q both ≤ role q + role q :=
    (HayateExceptions.union a q main key).trans (add_le_add
      (HayateRustPrices.cost _ _ _ _ _ hq size) (HayateRustPrices.cost _ _ _ _ _ hq size))
  exact (HayateLogTransfer.transfer a q _).trans (add_le_add
    (sub.trans ((HayateExceptions.union a q both bad).trans (add_le_add le
      (HayateMeasurement.collisions enc a hq)))) le_rfl)
end
end FormalProof4FHE.HasteBoots.HayateRustScreen
