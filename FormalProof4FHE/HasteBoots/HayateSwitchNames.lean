module
public import FormalProof4FHE.HasteBoots.HayateSwitchAddresses

@[expose] public section
/-! Reconstruct earlier challenges using the same oracle. Names may omit
answers if the prefix can be recovered from its name and prior responses.
No adversary-independent decoder of the whole prefix is required. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

namespace Dialogue

variable {Y : Type} [Fintype Y] {D R n : ℕ}
variable {Z : Type} {M : Type*} {p : Dialogue Y D R}


def matchesPrefix : (p : Dialogue Y D R) → (p.Addr → Y) → p.Addr → Prop
  | .finish _,_,a => nomatch a
  | @Dialogue.send _ _ _ _ _ _ _ k,f,t => (k t.1).matchesPrefix (fun u => f ⟨t.1,u⟩) t.2
  | @Dialogue.draw _ _ _ _ _ _ _ r k,f,t => t.elim True fun v => r.read (f none) = some v.1 ∧
      (k v.1).matchesPrefix (fun u => f (some ⟨v.1,u⟩)) v.2

theorem located (p : Dialogue Y D R) (a : p.Play) (f : p.Addr → Y) (i : ℕ)
    {t : p.Addr} (h : p.locate a f i = some t) : p.depth t = i ∧ p.matchesPrefix f t := by
  induction p generalizing i with
  | finish => exact nomatch t
  | send k ih =>
    rw [locate] at h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ih _ _ _ _ hu
  | draw r k ih =>
    cases i with
    | zero =>
      have : t = none := (Option.some.inj h).symm
      subst t
      exact ⟨rfl,trivial⟩
    | succ i =>
      rw [locate] at h
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      have r := ih _ _ _ _ hu
      exact ⟨congrArg Nat.succ r.1,hx,r.2⟩

/-- Two requirements on the registered names. Phase is determined by the
name alone. Challenge values may be recovered by replaying earlier names. -/
structure Names (p : Dialogue Y D R) (Z : Type) (M : Type*) where
  play : M → p.Play
  name : M → p.Addr → Z
  valid : M → p.Addr → Prop
  phase : ∀ m t u v, valid m t → valid u v → name m t = name u v → p.depth t = p.depth v
  unique : ∀ (f : Z → Y) m t u v, valid m t → valid u v → name m t = name u v →
    p.matchesPrefix (f ∘ name m) t → p.matchesPrefix (f ∘ name u) v → t = v

namespace Names

variable (c : Names p Z M)

def atLevel (i : ℕ) (z : Option Z) : Prop :=
  z.elim True fun x => ∃ m t, c.valid m t ∧ c.name m t = x ∧ p.depth t = i

def reached (n : ℕ) (f : Option Z → Y) (m : M) : Prop :=
  ∀ i < n, ∀ t, p.locate (c.play m) (fun a => f (some (c.name m a))) i = some t → c.valid m t

def event (n : ℕ) (f : Option Z → Y) (m : M) : Prop :=
  p.win (c.play m) (fun t => f (some (c.name m t))) ∧ c.reached n f m

theorem prior {i : ℕ} {m : M} {t : p.Addr} (ok : c.valid m t)
    (before : p.depth t < i) : ¬c.atLevel i (some (c.name m t)) := by
  rintro ⟨u,v,h,eq,d⟩
  exact before.ne ((c.phase m t u v ok h eq.symm).trans d)

end Names

end Dialogue

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
