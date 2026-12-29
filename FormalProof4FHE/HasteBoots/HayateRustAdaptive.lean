module
public import FormalProof4FHE.HasteBoots.HayateRustScreen
public import FormalProof4FHE.HasteBoots.HayateMeasured

@[expose] public section
/-!
# Choosing a verification branch after the public computation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAdaptive

open InputIndexedOracle (Input)
open HayateClean (Work keep)
open HayateMixed (Registers)
open HayateRustSelector (Detector)
open HayateRustScreen (message Branch)
open HayateRustPrices (combined error)
open HayateJoint (observe)
open HayateJournal (State tape trim digest)
open HayateByteCalls (machine)
open HayateByteDomain (D X)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {A χ S B J : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype χ] [DecidableEq χ] [Nonempty χ] [Fintype B] [DecidableEq B]
    [Fintype J] (enc : χ ↪ Input) (which : Detector A J)
    (pick : S → J) (menu : ∀ j, Branch enc which S j) {q : ℕ}
theorem joint (p : HayateXof.Circuit A χ B) (project : Registers A χ B → State χ S)
    (hq : q ≤ 2 * (2^64+2^40)) (size : Fintype.card J ≤ 2048) :
    HayateXof.probability p q (observe (message enc which pick menu project).actual) ≤
      combined q := by
  apply HayateXof.transfer
  intro y
  rw [HayateJoint.project]
  exact HayateRustScreen.both enc which pick menu (project ∘ Prod.snd)
    (HayateXof.simulate p y) hq size

theorem coherent (p : HayateReversible.Circuit A χ B) (project : Work A χ B → State χ S)
    (hq : q ≤ 2^64+2^40) (size : Fintype.card J ≤ 2048) :
    HayateReversible.probability p q (observe (message enc which pick menu project).actual) ≤
      combined (2*q) := by
  rw [HayateReversible.measure]
  exact joint enc which pick menu (HayateReversible.simulate p) (project ∘ keep)
    (Nat.mul_le_mul_left 2 hq) size

theorem journal (u : HayateAfter.Machine A χ S) (n : ℕ)
    (p : HayateReversible.Circuit A χ B) (init : Work A χ B → S)
    (budget : q ≤ 2^64) (cap : n ≤ 2^40) (size : Fintype.card J ≤ 2048) :
    HayateJournal.chance u n p q init
      (fun t z => (menu (pick z.1)).check (tape t) z) ≤ error q n := by
  let g := observe (message enc which pick menu id).actual
  refine (HayateJournal.mono u n p q init (g := g) ?_).trans ?_
  · intro t z h
    refine ⟨h,?_⟩
    change HayateConsistency.agrees (trim (HayateJournal.result u t (init z) n).2) (digest t)
    rw [HayateJournal.untouched u t _ n cap]
    exact HayateJournal.consistent _ _ _ _
  obtain ⟨R,hR,dR,c,project,h⟩ :=
    HayateAfter.realizes (HayateJournal.track u) p q (HayateJournal.start ∘ init) n
  unfold HayateJournal.chance
  rw [← h]
  exact coherent enc which pick menu c project (Nat.add_le_add budget cap) size

variable {m : ℕ} (tag : Detector (D m) J) (terms : ∀ j, Branch (HayateByteDomain.right m) tag S j)
    (v : HayateByteCalls.Verifier m S) (steps : ℕ) (init : Work (D m) (X m) B → S)
    (test : S → Prop) (domain : 34 ≤ m)

include domain in
theorem measured (p : HayateReversible.Circuit (D m) (X m) B)
    (budget : q ≤ 2^64) (cap : steps ≤ 2^40) (size : Fintype.card J ≤ 2048)
    (ok : HayateMeasured.Holds v steps init
      (fun t z => test z.1 → (terms (pick z.1)).check (tape t) z)) :
    HayateMeasured.ordinary v steps p q init test ≤ error q steps := by
  let _ := HayateByteDomain.populated domain
  rw [HayateMeasured.unobserved]
  refine (HayateMeasured.mono _ _ _ _ _ ok).trans ?_
  rw [HayateMeasured.exact]
  exact journal _ _ pick terms (machine v) steps p init budget cap size
end
end FormalProof4FHE.HasteBoots.HayateRustAdaptive
