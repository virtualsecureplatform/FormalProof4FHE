module
public import FormalProof4FHE.HasteBoots.HayateHybrid

@[expose] public section
/-!
# Quantum finding with a changing hidden database

A terminal basis state names one challenge address. The test can
depend on the side register and on the whole challenge table except
the value being tested. The proof resamples just the named address
and sums the squared amplitudes over all addresses. Only a single
final measurement is needed.
-/
namespace FormalProof4FHE.HasteBoots.HayateFinding

open HayateHybrid (Circuit)
open HayateWave (Wave mass amp cut)
open HayateSelection (rare port part)
open HayateAverage (mean rms)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

variable {D Y I : Type} [DecidableEq D] [Fintype I] (c : Circuit D Y I) (q : ℕ)
    (s : I → D) (f : D → Y) (p : D → Y → I → Prop) {ε δ : ℝ}

def rate (q : ℕ) (ε δ : ℝ) := ((2*q+1)*√ε + δ*q*(q+1))^2

def score (x : D) (y : Y) :=
  part s p (c.run (Function.update f x y) q) x y

theorem compare (x : D) (y : Y) :
    score c q s f p x y ≤ part s p (c.run f q) x y + c.marked f p q x y := by
  let u := c.run (Function.update f x y) q
  let v := c.run f q
  have eq : cut (p x y) (port s u x) =
      cut (p x y) (port s v x) + port s (cut (p x y) (u-v)) x := by
    funext i
    by_cases a : p x y i <;> by_cases b : s i = x <;> simp [port,cut,a,b]
  change amp (cut (p x y) (port s u x)) ≤ _
  rw [eq]
  exact (HayateWave.triangle _ _).trans (add_le_add le_rfl (HayateWave.projection _ _))

variable [Fintype D] [Fintype Y] [Nonempty Y]

theorem resampled (he : 0 ≤ ε) (hd : 0 ≤ δ) (small : ∀ x, rare (p x) ε)
    (side : ∀ j < q, ∀ x y, (c.gate j).Compatible (p x y) δ) :
    (∑ x, mean fun y => score c q s f p x y ^ 2) ≤ rate q ε δ := by
  have h := (HayateAverage.larger (fun x y => HayateWave.pos _)
    (compare c q s f p)).trans (HayateAverage.triangle _ _)
  have le := h.trans (add_le_add (HayateSelection.marked s p (c.run f q) small he (c.size f q))
    (c.comparison f p q he hd small side))
  rw [← HayateAverage.square,rate]
  apply pow_le_pow_left₀ (HayateAverage.pos _)
  exact le.trans_eq (by ring)

variable (test : (D → Y) → D → Y → I → Prop)

def win := fun i => test f (s i) (f (s i)) i

def hit (x : D) :=
  mass (cut (test f x (f x)) (port s (c.run f q) x))

omit [Fintype Y] [Nonempty Y] in
theorem partition :
    mass (cut (win s f test) (c.run f q)) = ∑ x, hit c q s f test x := by
  rw [← HayateWave.choose s]
  refine sum_congr rfl fun x _ => ?_
  unfold hit
  congr 1
  funext i
  by_cases h : s i = x <;> simp [cut,port,win,h]

def probability (e : (D → Y) → I → Prop) :=
  mean fun g => mass (cut (e g) (c.run g q))

variable (fixed : ∀ g x y, test (Function.update g x y) x = test g x)
include fixed

theorem redraw :
    probability c q (fun g => win s g test) =
      mean (fun g => ∑ x, mean (fun y => score c q s g (test g) x y ^ 2)) := by
  unfold probability
  simp_rw [partition]
  rw [← HayateAverage.sum_mean (fun x g => hit c q s g test x),
    ← HayateAverage.sum_mean (fun x g => mean fun y => score c q s g (test g) x y ^ 2)]
  refine sum_congr rfl fun x _ => ?_
  rw [← HayateSelection.exchange x (fun g => hit c q s g test x)]
  simp only [hit,fixed,Function.update_self,score,part,HayateWave.square]

theorem find (he : 0 ≤ ε) (hd : 0 ≤ δ) (small : ∀ g x, rare (test g x) ε)
    (side : ∀ g, ∀ j < q, ∀ x y, (c.gate j).Compatible (test g x y) δ) :
    probability c q (fun g => win s g test) ≤ rate q ε δ := by
  rw [redraw c q s test fixed]
  exact HayateAverage.le fun g => resampled c q s g (test g) he hd (small g) (side g)

end
end FormalProof4FHE.HasteBoots.HayateFinding
