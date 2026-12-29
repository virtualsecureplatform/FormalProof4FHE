module
public import FormalProof4FHE.HasteBoots.HayateQueryCosts

@[expose] public section
/-!
# Two roles with arbitrary correlations and a common hash log

The compressed event is the union of sampler and algebraic failures
in either role, and one collision event. The conclusion concerns
the real two-function circuit. Only the terminal log has to be
consistent. The reduction does not measure a database between calls.
-/
namespace FormalProof4FHE.HasteBoots.HayateExceptions

open InputIndexedOracle (Input)
open HayateSide (Space Visible bound)
open HayateQueryCosts (stop role combined)
open HayateVerifier (wide)
open HayateHalting (Fits)
open HayateProbeFinding (Rule)
open HayateTwoOracles (Program)
open HayateLogTransfer (Transcript chance observed)
open HayateMeasurement (collision)
open HayateWave (mass cut)
open HayateAverage (mean)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1024

structure Tests (D Y V : Type) [DecidableEq D] [Fintype Y] (bs : List Bool) where
  interrupt : Fin bs.length → Rule D Y V
  test : Fin bs.length → Rule D Y V
  few : ∀ i, (interrupt i).cheap stop
  price : ∀ i, (test i).cheap (HayateCosts.charge (wide bs) i)

variable {D Y X B : Type} [DecidableEq D] [Fintype Y] {bs ks : List Bool} {q : ℕ}

def loss (enc : X ↪ Input) (r : Tests D Y (Visible X B) bs) (f : D → Y) (z : Space X B) :=
  ∃ i, Rule.hit enc (r.interrupt i) f z ∨ Rule.hit enc (r.test i) f z

variable [Fintype D] [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (a : Program D Y X B) (t : ℕ)

theorem union (p s : (D → Y) → Space X B → Prop) :
    observed a t (fun f z => p f z ∨ s f z) ≤ observed a t p + observed a t s := by
  unfold observed HayateFinding.probability
  rw [← HayateAverage.add]
  exact HayateAverage.mono (fun g => HayateWave.split _ _ _)

theorem any {J : Type} [Fintype J] (p : J → (D → Y) → Space X B → Prop) :
    observed a t (fun f z => ∃ i, p i f z) ≤ ∑ i, observed a t (p i) := by
  unfold observed HayateFinding.probability
  rw [HayateAverage.sum_mean]
  exact HayateAverage.mono (fun g => HayateWave.union _ _)

variable [Nonempty Y] (enc : X ↪ Input) (r : Tests D Y (Visible X B) bs)
    (s : Tests D Y (Visible X B) ks)

theorem one (hq : q ≤ 2 * (2^64+2^40)) (size : Fits bs) :
    observed a q (loss enc r) ≤ role q := by
  let p := fun i f z => Rule.hit enc (r.interrupt i) f z ∨ Rule.hit enc (r.test i) f z
  refine (any a q p).trans ((sum_le_sum ?_).trans (HayateQueryCosts.per_role hq size))
  intro i _
  exact (union a q (Rule.hit enc (r.interrupt i)) (Rule.hit enc (r.test i))).trans
    (add_le_add (Rule.find enc a _ hq (by unfold stop; positivity) (r.few i))
      (Rule.find enc a _ hq (HayateQueryCosts.charge_pos i) (r.price i)))

variable (w : Transcript D Y X (Visible X B))

def covered :=
  ∀ f z, w.simulated f z → z.2.CollisionFree → loss enc r f z ∨ loss enc s f z

theorem both (hq : q ≤ 2 * (2^64+2^40)) (hr : Fits bs) (hs : Fits ks) (h : covered enc r s w) :
    chance a q w.actual ≤ combined q := by
  let bad := fun _ : D → Y => (collision (X := X) (B := B))
  let either := fun f z => loss enc r f z ∨ loss enc s f z
  have sub : observed a q w.simulated ≤ observed a q (fun f z => either f z ∨ bad f z) := by
    refine HayateAverage.mono (fun f => HayateWave.mono ?_ _)
    intro z ok
    by_cases good : z.2.CollisionFree
    · exact Or.inl (h f z ok good)
    exact Or.inr good
  have left : observed a q either ≤ role q + role q :=
    (union a q _ _).trans (add_le_add (one a enc r hq hr) (one a enc s hq hs))
  exact (HayateLogTransfer.transfer a q w).trans (add_le_add
    (sub.trans ((union a q either bad).trans (add_le_add left
      (HayateMeasurement.collisions enc a hq)))) le_rfl)

end
end FormalProof4FHE.HasteBoots.HayateExceptions
