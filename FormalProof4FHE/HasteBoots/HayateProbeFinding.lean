module
public import FormalProof4FHE.HasteBoots.HayateMeasurement
public import FormalProof4FHE.HasteBoots.HayateLogTransfer

@[expose] public section
/-!
# A request whose exceptional set depends on extracted data

An output names the request. The reader can use every challenge
outside that address and a bounded probe of the shared database.
The name can be recorded by the final verifier and need not be
independent of earlier challenges or hash calls.
-/
namespace FormalProof4FHE.HasteBoots.HayateProbeFinding

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open HayateSide (Visible Space Memory bound)
open HayateDatabase (Probe cache)
open HayateTwoOracles (Program)
open HayateLogTransfer (observed)
open HayateFinding (rate)
open Quantum Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

structure Rule (D Y V : Type) [DecidableEq D] where
  name : V → D
  read : (D → Y) → D → Probe (Y → Prop) (2^40)
  fixed : ∀ f x y, read (Function.update f x y) x = read f x

namespace Rule

variable {D Y V X B : Type} [DecidableEq D]

def test (enc : X ↪ Input) (r : Rule D Y V) (f : D → Y) (x : D) (y : Y)
    (z : V × Memory X) :=
  ((r.read f x).label enc z.2).elim False fun p => p y

def hit (enc : X ↪ Input) (r : Rule D Y V) (f : D → Y) (z : V × Memory X) :=
  HayateFinding.win (fun i => r.name i.1) f (test enc r) z

theorem on_free (enc : X ↪ Input) (r : Rule D Y V) (f : D → Y) (z : V × Memory X)
    (safe : z.2.CollisionFree) :
    hit enc r f z ↔
      (r.read f (r.name z.1)).read (cache enc z.2) (f (r.name z.1)) := by
  simp [hit,HayateFinding.win,test,Probe.label,safe]

variable [Fintype Y] {ε : ℝ}

def cheap (r : Rule D Y V) (ε : ℝ) :=
  ∀ f x old, ((univ.filter ((r.read f x).read old)).card : ℝ) / Fintype.card Y ≤ ε

theorem rare (enc : X ↪ Input) (r : Rule D Y V) (he : 0 ≤ ε) (good : r.cheap ε)
    (f : D → Y) (x : D) : HayateSelection.rare (test enc r f x) ε := by
  intro z
  by_cases h : z.2.CollisionFree
  · simpa only [test,Probe.label,ite_eq_left h,Option.elim_some] using good f x (cache enc z.2)
  simpa [test,Probe.label,h] using he

variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    [Fintype D] [Nonempty Y] (enc : X ↪ Input) (a : Program D Y X B)
    (r : Rule D Y (Visible X B)) {q : ℕ}

theorem find (hq : q ≤ 2 * (2^64+2^40)) (he : 0 ≤ ε) (good : r.cheap ε) :
    observed a q (hit enc r) ≤ rate q ε bound := by
  refine HayateFinding.find (a.joint q) q (fun i => r.name i.1) (test enc r)
    ?_ he HayateSide.positive (rare enc r he good) ?_
  · intro f x y
    unfold test
    rw [r.fixed]
  intro f j _ x y
  exact HayateMeasurement.compatible enc a (r.read f x)
    (fun v => v.elim False fun p => p y) hq le_rfl j

end Rule
end
end FormalProof4FHE.HasteBoots.HayateProbeFinding
