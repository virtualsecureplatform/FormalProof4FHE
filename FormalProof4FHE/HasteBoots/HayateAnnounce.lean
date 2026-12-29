module
public import FormalProof4FHE.HasteBoots.HayatePresentation
public import FormalProof4FHE.HasteBoots.HayateCompiler

@[expose] public section
/-!
# Registration using pre-challenge data in the public-coin game

A parser uses the prior transcript and the current prover message.
On a registered path it returns the current data of the verifier.
We prove prefix binding from this data, with no prefix-agreement
assumption on the exceptional sets. The same result applies without
a registration check if all accepted paths have the representation.
-/
namespace FormalProof4FHE.HasteBoots.HayateAnnounce

open HayatePresentation (View)
open HayateKnowledge (History)
open HayateInteraction (Game)
open HayateCircuit (Claim)
open HayateCompiler (Estimate estimate)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable {M A : Type} {k : ℕ} {bs : List Bool}

abbrev Schema (v : Game M A k bs) :=
  View (fun z : Claim k × History M => v.program z.1 z.2)

variable {v : Game M A k bs} (s : Schema v)

abbrev Parser := Claim k → History M → M → Option s.Data

variable (parse : Parser s)

def displayed (c : Claim k) (t : History M) :=
  ∀ i : Fin t.length, ∃ x, parse c (t.take i.val) t[i.val].1 = some x ∧
    s.shows (c,t) (Game.answers (t.take i.val)) x

def registered (v : Game M A k bs) (s : Schema v) (parse : Parser s) : Game M A k bs :=
  {v with check := fun c t z => v.check c t z ∧ displayed s parse c t}

theorem prior {t : History M} (full : t.length = bs.length) (i : Fin t.length) :
    (Game.answers (t.take i.val)).length < bs.length := by
  simp only [Game.answers,List.length_map,List.length_take,min_eq_left i.isLt.le]
  exact i.isLt.trans_eq full

theorem fixed (c : Claim k) (t u : History M) (ht : t.length = bs.length)
    (hu : u.length = bs.length) (a : displayed s parse c t) (b : displayed s parse c u)
    (i : Fin t.length) (j : Fin u.length)
    (past : t.take i.val = u.take j.val) (current : t[i.val].1 = u[j.val].1) :
    (v.test c t i).bad = (v.test c u j).bad := by
  obtain ⟨x,l,h⟩ := a i
  obtain ⟨y,r,h'⟩ := b j
  rw [past,current,r] at l
  obtain rfl := Option.some.inj l
  exact s.fixed _ _ _ _ _ (prior ht i) (prior hu j) h h'

theorem bound : (registered v s parse).bound :=
  fun c t u ht hu a b => fixed s parse c t u ht hu a.2 b.2

theorem complete (all : ∀ c t, t.length = bs.length → v.complete c t → displayed s parse c t) :
    v.bound :=
  fun c t u ht hu a b => fixed s parse c t u ht hu (all c t ht a) (all c u hu b)

theorem pq128 (ok : v.recovers) (limit : v.verifier.rounds ≤ 2^19) :
    Estimate (registered v s parse) := by
  refine estimate (registered v s parse) ?_ limit
  refine (registered v s parse).rrbr (bound s parse) ?_
  exact fun c t z log safe run accept => ok c t z log safe run accept.1

end
end FormalProof4FHE.HasteBoots.HayateAnnounce
