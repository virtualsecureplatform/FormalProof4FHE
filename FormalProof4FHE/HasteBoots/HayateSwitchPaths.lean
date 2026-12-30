module
public import FormalProof4FHE.HasteBoots.HayateSwitchGame
public import FormalProof4FHE.HasteBoots.HayateSwitchHead

@[expose] public section
/-! Adaptive challenge paths through the initial row combination and every partial sumcheck. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] [Fintype E] [Fintype I] [Fintype J] {d m t A n D : ℕ}
variable {C : I → (J → E) →ₗ[E] E} {e : J → Bits m} {z : Tape m t E}

def drawRows : (d : ℕ) → ((Fin d → E) → Game) → Game
  | 0,k => k Fin.elim0
  | d+1,k => .draw fun x : E => drawRows d fun γ => k (Fin.cons x γ)

def Messages (E : Type) : ℕ → Type
  | 0 => Unit
  | d+1 => Poly2 E × (E → Messages E d)

def sumRounds : (d : ℕ) → E → Messages E d → ((Fin d → E) → E → Game) → Game
  | 0,v,_,k => k Fin.elim0 v
  | d+1,v,p,k => .draw fun x : E =>
    sumRounds d (advance v p.1 x) (p.2 x) fun γ => k (Fin.cons x γ)

omit [Fintype E] [Fintype J] in
theorem collapse_cons (γ : Fin d → E) (x : E) (a : Table J (d+1) E) :
    collapse (Fin.cons x γ) a = collapse γ (fold a x) := by
  rw [collapse]
  simp

omit [Fintype E] in
theorem combine_cons (γ : Fin d → E) (x : E) (v : Bits (d+1) → E) :
    combine (Fin.cons x γ) v = combine γ (mixRows v x) := by
  rw [combine_succ]
  simp

theorem row_sound (cap : A ≤ Fintype.card I)
    (small : max (M I A) 2 * D ≤ Fintype.card E)
    {y : Table I d E} (ok : Clean C A e z y)
    (r : Table (Fin t) d E) (w : J → E) (v : Bits d → E)
    (wrong : ¬ Supports C A e z y r (fun a => targets w a = v))
    (k : (Fin d → E) → Game)
    (last : ∀ γ, ¬Leaf C A e z (collapse γ y) (collapse γ r) w (combine γ v) →
      Bounded D n (k γ)) : Bounded D (n+d) (drawRows d k) := by
  induction d with
  | zero => exact last Fin.elim0 fun h => wrong (zero_targets h)
  | succ d ih =>
    rw [drawRows]
    apply step_when (fun x =>
      Supports C A e z (fold y x) (fold r x) (fun a => targets w a = mixRows v x))
    · intro s hs
      have h := head_step cap ok r w v s (fun x hx => ⟨hs x hx,wrong⟩)
      exact (Nat.mul_le_mul_right _ (h.trans (max_le_max le_rfl (by decide : 1 ≤ 2)))).trans small
    intro x hx
    apply ih (folds_clean ok x) (fold r x) (mixRows v x) hx
    intro γ h
    apply last
    rwa [collapse_cons,collapse_cons,combine_cons]

theorem partial_sound (cap : A ≤ Fintype.card I)
    (small : max (M I A) 2 * D ≤ Fintype.card E)
    {y : Table I d E} (ok : Clean C A e z y)
    (r : Table (Fin t) d E) (w : Table J d E) (v : E)
    (wrong : ¬ Supports C A e z y r (fun a => total w a = v))
    (p : Messages E d) (k : (Fin d → E) → E → Game)
    (last : ∀ γ u, ¬Leaf C A e z (collapse γ y) (collapse γ r) (collapse γ w) u →
      Bounded D n (k γ u)) : Bounded D (n+d) (sumRounds d v p k) := by
  induction d generalizing v with
  | zero => exact last Fin.elim0 v fun h => wrong (zero_total h)
  | succ d ih =>
    rw [sumRounds]
    apply step_when (fun x =>
      Supports C A e z (fold y x) (fold r x)
        (fun a => total (fold w x) a = advance v p.1 x))
    · intro s hs
      have h := sumcheck_step cap ok r w v p.1 s (fun x hx => ⟨hs x hx,wrong⟩)
      exact (Nat.mul_le_mul_right _ h).trans small
    intro x hx
    apply ih (folds_clean ok x) (fold r x) (fold w x) (advance v p.1 x) hx
    intro γ u h
    apply last
    rwa [collapse_cons,collapse_cons,collapse_cons]


end
end FormalProof4FHE.HasteBoots.HayateSwitch
