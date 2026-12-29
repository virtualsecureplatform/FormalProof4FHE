module
public import FormalProof4FHE.HasteBoots.HayateKnowledge

@[expose] public section
/-!
# Recovering a knowledge state from an ordered annotated verifier

The prover messages can depend on the whole interaction so far. Each
prover message may be an entire vector. At a verifier move we select
one accepting continuation, if any. Prefix agreement applies only to
the current exceptional set, and only to two accepted completions.
The selected continuation can therefore be used to define a test
before the random response. Neither the verifier nor the extractor
needs to search for continuations.
-/
namespace FormalProof4FHE.HasteBoots.HayateInteraction

open HayateKnowledge (History Verifier flagged stopped)
open HayateChecks (Test Log Safe)
open HayateProfiles (Tape)
open HayateCircuit (Claim)
open HayateScript (Script Runs)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

variable {M A : Type} {k : ℕ} {bs : List Bool}

structure Game (M A : Type) (k : ℕ) (bs : List Bool) where
  positive : 0 < bs.length
  program : Claim k → History M → Script A bs
  check : Claim k → History M → A → Prop

namespace Game
variable (v : Game M A k bs) (c : Claim k) (t : History M)

def answers (t : History M) := t.map Prod.snd

def complete := v.check c t ((v.program c t).run (answers t))

def test (i : Fin t.length) := (v.program c t).current (answers (t.take i.val))

/-- Identical prover messages up to the current move and identical
    earlier public coins determine the bad-answer set for this move. -/
def bound := ∀ c t u, t.length = bs.length → u.length = bs.length →
  v.complete c t → v.complete c u → ∀ (i : Fin t.length) (j : Fin u.length),
  t.take i.val = u.take j.val → t[i.val].1 = u[j.val].1 →
    (v.test c t i).bad = (v.test c u j).bad

def possible (m : M) :=
  ∃ z : Σ h : History M, Fin h.length, z.1.length = bs.length ∧ v.complete c z.1 ∧
    t = z.1.take z.2.val ∧ m = z.1[z.2.val].1

def read (m : M) : Test :=
  if h : v.possible c t m then v.test c h.choose.1 h.choose.2 else .skip

theorem relevant (prefixes : v.bound) (len : t.length = bs.length) (accept : v.complete c t)
    (i : Fin t.length) :
    (v.read c (t.take i.val) t[i.val].1).bad = (v.test c t i).bad := by
  have h : v.possible c (t.take i.val) t[i.val].1 := ⟨⟨t,i⟩,len,accept,rfl,rfl⟩
  rw [read,dite_eq_left h]
  exact (prefixes c t _ len h.choose_spec.1 accept h.choose_spec.2.1 i _
    h.choose_spec.2.2.1 h.choose_spec.2.2.2).symm

def interrupted (t : History M) := flagged (fun h _ y => stopped h y) t

def verifier : Verifier M k where
  rounds := bs.length
  positive := v.positive
  test := v.read
  accept c h := interrupted h ∨ v.complete c h

def records : Log := fun y b => ∃ i : Fin t.length,
  y = t[i.val].2 ∧ b = (v.test c t i).bad

theorem run (len : t.length = bs.length) :
    Runs (v.records c t) (v.program c t) ((v.program c t).run (answers t)) := by
  have size : (answers t).length = t.length := List.length_map _
  apply Runs.replay _ _ (size.trans len)
  intro i
  refine ⟨⟨i.val,by omega⟩,?_,?_⟩
  · simp only [answers,List.getElem_map]
  simp only [test,answers,List.map_take]

theorem safe (prefixes : v.bound) (len : t.length = bs.length) (accept : v.complete c t)
    (clean : ¬ flagged (v.verifier.bad c) t) : Safe (v.records c t) := by
  rintro y b ⟨i,rfl,rfl⟩ bad
  apply clean
  refine ⟨i,Or.inr ?_⟩
  change (v.read c (t.take i.val) t[i.val].1).bad t[i.val].2
  rwa [v.relevant c t prefixes len accept i]

def recovers := ∀ c t z (log : Log), Safe log → Runs log (v.program c t) z →
  v.check c t z → c.faithful

theorem soundPath (prefixes : v.bound) (ok : v.recovers) : v.verifier.soundPath := by
  rintro c t len (early|full) clean
  · obtain ⟨i,stoppedAt⟩ := early
    exact (clean ⟨i,Or.inl stoppedAt⟩).elim
  exact ok c t _ _ (v.safe c t prefixes len full clean) (v.run c t len) full

theorem rrbr (prefixes : v.bound) (ok : v.recovers) : v.verifier.RRBR :=
  v.verifier.rrbr (v.soundPath prefixes ok)

end Game
end
end FormalProof4FHE.HasteBoots.HayateInteraction
