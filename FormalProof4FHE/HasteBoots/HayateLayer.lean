module
public import FormalProof4FHE.HasteBoots.HayateSelection

@[expose] public section
/-!
# One challenge query followed by a side computation

Changing one table entry only changes the query on the part of
the state addressed to that entry. A test of the hidden database
commutes exactly with the challenge query. For the side computation
we allow a bounded change in the amplitude of the test.
-/
namespace FormalProof4FHE.HasteBoots.HayateLayer

open HayateWave (Wave amp cut)
open HayateSelection (port)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

structure Map (I : Type) [Fintype I] where
  apply : Wave I → Wave I
  sub : ∀ v w, apply (v-w) = apply v - apply w
  small : ∀ v, amp (apply v) ≤ amp v

structure Step (D Y I : Type) [DecidableEq D] [Fintype I] where
  address : I → D
  ask : (D → Y) → Map I
  side : Map I
  atKey : ∀ f x y v,
    (ask (Function.update f x y)).apply v - (ask f).apply v =
      (ask (Function.update f x y)).apply (port address v x) -
        (ask f).apply (port address v x)

variable {D Y I : Type} [Fintype I] [DecidableEq D]

namespace Map
variable (A B : Map I)

def after : Map I where
  apply v := A.apply (B.apply v)
  sub _ _ := by rw [B.sub,A.sub]
  small _ := (A.small _).trans (B.small _)

def respects (p : I → Prop) := ∀ v, cut p (A.apply v) = A.apply (cut p v)

def drift (p : I → Prop) (δ : ℝ) :=
  ∀ v, amp (cut p (A.apply v)) ≤ amp (cut p v) + δ * amp v

theorem same {p : I → Prop} (h : A.respects p) (v : Wave I) :
    amp (cut p (A.apply v)) ≤ amp (cut p v) := by rw [h]; exact A.small _

theorem surround (C : Map I) {p : I → Prop} {δ : ℝ} (hd : 0 ≤ δ)
    (hA : A.respects p) (hB : B.drift p δ) (hC : C.respects p) :
    (A.after (B.after C)).drift p δ := by
  intro v
  exact (A.same hA _).trans ((hB _).trans
    (add_le_add (C.same hC _) (mul_le_mul_of_nonneg_left (C.small _) hd)))

end Map

namespace Step
variable (a : Step D Y I) (f : D → Y) (x : D) (y : Y) (u v : Wave I)

def next (v : Wave I) := a.side.apply ((a.ask f).apply v)

theorem small : amp (a.next f v) ≤ amp v :=
  (a.side.small _).trans ((a.ask f).small _)

def Compatible (p : I → Prop) (δ : ℝ) :=
  (∀ g, (a.ask g).respects p) ∧ a.side.drift p δ

def diff := (a.ask (Function.update f x y)).apply u - (a.ask f).apply v

theorem change : a.diff f x y u v =
    (a.ask (Function.update f x y)).apply (u-v) +
      ((a.ask (Function.update f x y)).apply (port a.address v x) -
        (a.ask f).apply (port a.address v x)) := by
  rw [diff,Map.sub,← a.atKey]
  abel

theorem raw : amp (a.diff f x y u v) ≤ amp (u-v) + 2 * amp (port a.address v x) := by
  rw [change,two_mul]
  exact (HayateWave.triangle _ _).trans (add_le_add (Map.small _ _)
    ((HayateWave.minus _ _).trans (add_le_add (Map.small _ _) (Map.small _ _))))

theorem local_change {p : I → Prop} {δ : ℝ} (h : a.Compatible p δ) :
    amp (cut p (a.diff f x y u v)) ≤ amp (cut p (u-v)) + 2 * amp (cut p (port a.address v x)) := by
  have eq : cut p (a.diff f x y u v) = a.diff f x y (cut p u) (cut p v) := by
    rw [diff,HayateWave.sub,h.1 _,h.1 _]
    rfl
  have ec : port a.address (cut p v) x = cut p (port a.address v x) := by
    funext i
    by_cases hp : p i <;> simp [port,cut,hp]
  rw [eq,← ec,HayateWave.sub]
  exact a.raw _ _ _ _ _

theorem compare :
    amp (a.next (Function.update f x y) u - a.next f v) ≤
      amp (u-v) + 2 * amp (port a.address v x) := by
  rw [next,next,← Map.sub]
  exact (a.side.small _).trans (a.raw _ _ _ _ _)

theorem projected {p : I → Prop} {δ : ℝ} (hd : 0 ≤ δ) (h : a.Compatible p δ) :
    amp (cut p (a.next (Function.update f x y) u - a.next f v)) ≤
      amp (cut p (u-v)) + 2 * amp (cut p (port a.address v x)) +
      δ * (amp (u-v) + 2 * amp (port a.address v x)) := by
  rw [next,next,← Map.sub]
  exact (h.2 _).trans (add_le_add (a.local_change _ _ _ _ _ h)
    (mul_le_mul_of_nonneg_left (a.raw _ _ _ _ _) hd))

end Step
end
end FormalProof4FHE.HasteBoots.HayateLayer
