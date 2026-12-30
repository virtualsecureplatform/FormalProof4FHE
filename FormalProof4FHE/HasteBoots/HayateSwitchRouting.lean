module
public import FormalProof4FHE.HasteBoots.HayateSwitchAddresses

@[expose] public section
/-! The proof can choose the names of its oracle requests. The decoder is
fixed before sampling the oracle. Causality holds even for malformed proofs
because replay masks unrecognized prefixes. Successful decoding is needed only
on the actual path. With full transcript prefixes decoding is unconditional. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

namespace Dialogue

variable {Y : Type} [Fintype Y] {D R n : ℕ}
variable {Z : Type} {M : Type*} {p : Dialogue Y D R}

/-- The tag can depend on the proof and the entire transcript so far. -/
structure Routing (p : Dialogue Y D R) (Z : Type) (M : Type*) where
  decode : Z → Option p.Addr
  tag : M → p.Addr → Z
  dummy : Z
  play : M → p.Play

namespace Routing

variable (c : Routing p Z M)


def linked (n : ℕ) (f : Z → Y) (m : M) :=
  ∀ i < n, ∀ t, p.locate (c.play m) (f ∘ c.tag m) i = some t →
    c.decode (c.tag m t) = some t

def event (n : ℕ) (f : Z → Y) (m : M) :=
  p.win (c.play m) (f ∘ c.tag m) ∧ c.linked n f m

def test (i : Fin n) (z : Z) (y : Y) : Prop :=
  (c.decode z).elim False fun t => p.depth t = i.val ∧ p.bad n t y

theorem small_test (i : Fin n) (z : Z) :
    (univ.filter (c.test i z)).card * R ≤ Fintype.card Y := by
  unfold test
  cases c.decode z with
  | none =>
    refine (Nat.mul_le_mul_right R (card_eq_zero.mpr ?_).le).trans (by simp)
    exact eq_empty_iff_forall_notMem.mpr fun _ h => (mem_filter.mp h).2
  | some t =>
    refine (Nat.mul_le_mul_right R (card_le_card ?_)).trans (p.small n t)
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.2⟩

variable [Zero Y]

def masked (f : Z → Y) (m : M) (t : p.Addr) :=
  if c.decode (c.tag m t) = some t then f (c.tag m t) else 0

def guess (i : Fin n) (f : Z → Y) (m : M) :=
  (p.locate (c.play m) (c.masked f m) i.val).elim c.dummy (c.tag m)

theorem causal_guess (i : Fin n) (f g : Z → Y)
    (same : ∀ z, (∀ y, ¬c.test i z y) → f z = g z) : c.guess i f = c.guess i g := by
  funext m
  unfold guess
  rw [p.causal (c.play m) i.val (c.masked f m) (c.masked g m) ?_]
  intro t ht
  unfold masked
  split
  · rename_i eq
    exact same _ fun y => by simp [test,eq,ht.ne]
  · rfl

theorem detected (hp : Protected n p) (f : Z → Y) (m : M) (hw : c.event n f m) :
    ∃ i : Fin n, c.test i (c.guess i f m) (f (c.guess i f m)) := by
  obtain ⟨i,hi,t,loc,dep,hit⟩ := p.cover hp _ _ hw.1
  have dec := hw.2 i hi t loc
  have loc' : p.locate (c.play m) (c.masked f m) i = some t := by
    refine (p.replay (c.play m) i (f ∘ c.tag m) (c.masked f m) ?_).symm.trans loc
    intro j hj u hu
    simp [masked,hw.2 j (hj.trans hi) u hu]
  refine ⟨⟨i,hi⟩,?_⟩
  simpa only [test,guess,loc',Option.elim_some,dec,Function.comp_apply] using And.intro dep hit

end Routing

def full (p : Dialogue Y D R) (play : M → p.Play) : Routing p (Option p.Addr) M :=
  ⟨id,fun _ => some,none,play⟩

theorem full_event (play : M → p.Play) (f : Option p.Addr → Y) (m : M) :
    (p.full play).event n f m ↔ p.win (play m) (fun t => f (some t)) :=
  ⟨fun h => h.1,fun h => ⟨h,fun _ _ _ _ => rfl⟩⟩

end Dialogue

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
