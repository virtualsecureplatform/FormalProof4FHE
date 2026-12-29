module
public import FormalProof4FHE.HasteBoots.HayateOverlap

@[expose] public section
/-!
# Causal replay of two successive roles

The key-switching verifier may use the entire main history and the
same auxiliary hash oracle. The only restriction on the earlier
reads is at most one address in a given key slot, with no identical
address reused in that slot. The latter property is needed only on
the path being charged, never across all possible submissions.
-/
namespace FormalProof4FHE.HasteBoots.HayatePaths

open HayateProfiles (Tape)
open HayateAddress (Leaf)
open HayateOrder (Transcript)
open HayateOverlap (ready)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {D : Type} {W : QReg → Type} {ms ks : List Bool}

theorem history (t : Transcript D W ms) (f g : D → Tape) (l : Leaf W)
    (n : ℕ) (hn : n ≤ ms.length)
    (steps : ∀ j : Fin ms.length, j.val < n → t.request j f l = t.request j g l)
    (answers : ∀ j : Fin ms.length, j.val < n → f (t.query j f l) = g (t.query j f l)) :
    t.history f l n = t.history g l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let j : Fin ms.length := ⟨n,hn⟩
    have old := ih (by omega) (fun k hk => steps k (by omega))
      (fun k hk => answers k (by omega))
    have atj : t.query j f l = t.query j g l := by rw [Transcript.query,Transcript.query,
      steps j (Nat.lt_succ_self n),old]
    rw [t.step f l j,t.step g l j,old,answers j (Nat.lt_succ_self n),atj]

variable (m : Transcript D W ms) (k : Transcript D W ks)

/-- Sufficient dependencies at the message constructors. Side
    operations may read the oracle outside the slot being considered. -/
structure Follows : Prop where
  earlier : ∀ (i : Fin ks.length) f g,
    (∀ z, k.tag z ≠ some i → f z = g z) → ∀ j, m.request j f = m.request j g
  later : ∀ (i : Fin ks.length) f g l,
    (∀ z, k.tag z ≠ some i → f z = g z) →
    m.history f l ms.length = m.history g l ms.length →
    ∀ j, j ≤ i → k.request j f l = k.request j g l

theorem follows (ok : Follows m k) (i : Fin ks.length) (f g : D → Tape) (l : Leaf W)
    (off : ∀ z, k.tag z ≠ some i → f z = g z)
    (on : ∀ j, f (m.query j f l) = g (m.query j f l)) : k.query i f l = k.query i g l := by
  have old := history m f g l ms.length le_rfl
    (fun j _ => congrFun (ok.earlier i f g off j) l) (fun j _ => on j)
  have msg := ok.later i f g l off old
  have prev := history k f g l i.val i.isLt.le (fun j h => msg j (Nat.le_of_lt h))
    (fun j lt => off _ (by
      rw [Transcript.query,k.tagged]
      intro eq
      exact (Nat.ne_of_lt lt) (congrArg Fin.val (Option.some.inj eq))))
  rw [Transcript.query,Transcript.query,msg i le_rfl,prev]

def one (f : D → Tape) (l : Leaf W) :=
  ∀ i j j', k.tag (m.query j f l) = some i → k.tag (m.query j' f l) = some i →
    m.query j f l = m.query j' f l

def disjoint (f : D → Tape) (l : Leaf W) :=
  ∀ i j, k.query i f l ≠ m.query j f l

theorem supportedAt (ok : Follows m k) (f : D → Tape) (l : Leaf W)
    (unique : one m k f l) (i : Fin ks.length)
    (distinct : ∀ j, k.query i f l ≠ m.query j f l) :
    HayatePrior.supported (k.schedule.domain i) (k.query i) f l := by
  by_cases has : ∃ j, k.tag (m.query j f l) = some i
  · obtain ⟨j,hj⟩ := has
    refine ⟨some (m.query j f l),fun e => distinct j (Option.some.inj e),?_⟩
    intro g h
    refine follows m k ok i f g l (fun x hx => h x (Or.inl hx)) ?_
    intro a
    by_cases here : k.tag (m.query a f l) = some i
    · exact h _ (Or.inr (congrArg some (unique i j a hj here)))
    exact h _ (Or.inl here)
  refine ⟨none,by simp,?_⟩
  intro g h
  exact follows m k ok i f g l (fun x hx => h x (Or.inl hx))
    (fun j => h _ (Or.inl (fun eq => has ⟨j,eq⟩)))

theorem supported (ok : Follows m k) (f : D → Tape) (l : Leaf W)
    (unique : one m k f l) (distinct : disjoint m k f l) : ready k.schedule f l :=
  fun i => supportedAt m k ok f l unique i (distinct i)

end
end FormalProof4FHE.HasteBoots.HayatePaths
