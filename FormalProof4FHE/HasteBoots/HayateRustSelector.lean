module
public import FormalProof4FHE.HasteBoots.HayateExceptions
public import FormalProof4FHE.HasteBoots.HayateFollow

@[expose] public section
/-!
# Charging a request whose branch is identified by the address
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSelector

open InputIndexedOracle (Input)
open HayateSide (Visible Space Memory bound)
open HayateDatabase (Probe cache)
open HayateFollow (Decoder follow constant)
open HayateTwoOracles (Program)
open HayateLogTransfer (observed)
open HayateFinding (rate)
open HayateProbeFinding (Rule)
open Quantum Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {D Y V X B J : Type} [DecidableEq D]
/-- A successful history lookup identifies the public statement size. -/
abbrev Detector (D J : Type) := D → Decoder J 5

variable (select : V → J) (which : Detector D J) (family : J → Rule D Y V)

/-- The name is selected from the public output. The decoder at that
address has no access to the current challenge or to the output. -/
def request (f : D → Y) (x : D) : Probe (Y → Prop) (5+2^40) :=
  follow (which x).toProbe fun o =>
    o.elim (constant (2^40) (fun _ => False)) (fun j => (family j).read f x)

def selected (z : V) := (family (select z)).name z

def test (enc : X ↪ Input) (f : D → Y) (x : D) (y : Y)
    (z : V × Memory X) :=
  ((request which family f x).label enc z.2).elim False fun p => p y

def hit (enc : X ↪ Input) (f : D → Y) (z : V × Memory X) :=
  HayateFinding.win (fun i => selected select family i.1) f (test which family enc) z

theorem at_selected (enc : X ↪ Input) (f : D → Y) (z : V × Memory X)
    (free : z.2.CollisionFree) (j : J) (eq : select z.1 = j)
    (marked : (which ((family j).name z.1)).read (cache enc z.2) = some j)
    (ok : Rule.hit enc (family j) f z) : hit select which family enc f z := by
  have actual := (Rule.on_free enc _ f z free).mp ok
  simpa only [hit,HayateFinding.win,test,Probe.label,ite_eq_left free,Option.elim_some,
    selected,eq,request,follow,marked] using actual

variable [Fintype Y] {ε : ℝ}

theorem rare (enc : X ↪ Input) (he : 0 ≤ ε) (good : ∀ j, (family j).cheap ε)
    (f : D → Y) (x : D) : HayateSelection.rare (test which family enc f x) ε := by
  intro z
  by_cases h : z.2.CollisionFree
  · simp only [test,Probe.label,ite_eq_left h,Option.elim_some,request,follow]
    cases e : (which x).read (cache enc z.2) with
    | none =>
      refine le_trans (le_of_eq ?_) he
      apply div_eq_zero_iff.mpr
      left
      rw [Nat.cast_eq_zero,Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem (fun _ mem => (Finset.mem_filter.mp mem).2)
    | some j => exact good j f x _
  simpa [test,Probe.label,h] using he

variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    [Fintype D] [Nonempty Y] (enc : X ↪ Input) (a : Program D Y X B)
    (branch : Visible X B → J) (r : J → Rule D Y (Visible X B)) {q : ℕ}

theorem find (hq : q ≤ 2 * (2^64+2^40)) (he : 0 ≤ ε) (good : ∀ j, (r j).cheap ε) :
    observed a q (hit branch which r enc) ≤ rate q ε bound := by
  refine HayateFinding.find (a.joint q) q (fun i => selected branch r i.1)
    (test which r enc) ?_ he HayateSide.positive (rare which r enc he good) ?_
  · intro f x y
    have same : (fun j => (r j).read (Function.update f x y) x) =
        fun j => (r j).read f x := funext fun j => (r j).fixed f x y
    unfold test request
    rw [same]
  intro f j _ x y
  exact HayateMeasurement.compatible_large enc a (request which r f x)
    (fun v => v.elim False fun p => p y) hq (by decide) j
end
end FormalProof4FHE.HasteBoots.HayateRustSelector
