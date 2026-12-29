module
public import FormalProof4FHE.HasteBoots.HayateFramed

@[expose] public section
/-!
# Early exits using only the reached input

A short field draw can be identified at its own address. At a rejected
reciprocal we read the preceding effective input from the frames of the
current child. We do not quantify over the other leaves or demand that
their previous inputs be well formed. If the second role stops, only
the child in progress needs a matching parent seed. A parent draw
requires no child header at all.
-/
namespace FormalProof4FHE.HasteBoots.HayatePartial

open InputIndexedOracle (Input)
open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateQuantumFold (scalar)
open HayateFramed (adjacent previous records restores child header)
open HayateSeeds (Seed take Draw)
open HayateDispatch (Plan)
open HayateOrder (Transcript)
open HayateAddress (Leaf Schedule)
open HayatePrior (supported)
open HayateStops (short stop)
open HayateTable (publicRow)
open HayatePositions (first second)
open HayateRole (Role calls)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {D : Type} {W : QReg → Type} {bs ms ks : List Bool}

def prior (bytes : D → Input) (f : D → Tape) (z : D) : K :=
  if h : ∃ x, adjacent (bytes x) (bytes z) then scalar (f h.choose) else 0

variable (bytes : D → Input) (t : Transcript D W bs)
    (i : Fin bs.length) (f : D → Tape) (l : Leaf W)

def stopped :=
  let z := t.query i f l
  short (f z) ∨ ∃ j, j < i ∧ adjacent (bytes (t.query j f l)) (bytes z) ∧
    stop (scalar (f (t.query j f l))) (f z)

theorem shortage {n : ℕ} (bound : n ≤ 548)
    (fail : HayateTape.read n (f (t.query i f l)) = none) : stopped bytes t i f l :=
  Or.inl (HayateStops.shortage bound fail)

theorem reciprocal {A : Type} {n : ℕ} (job : HayateGrand.Job A n)
    (legal : ∀ a, publicRow (List.ofFn (job.table a))) (j : Fin bs.length) (lt : j < i)
    (prev : adjacent (bytes (t.query j f l)) (bytes (t.query i f l)))
    (fail : job.retry (scalar (f (t.query j f l)),scalar (f (t.query i f l)))) :
    stopped bytes t i f l :=
  Or.inr ⟨j,lt,prev,HayateStops.reciprocal job.columns (HayateTable.rows job legal) fail⟩

theorem frozen (g : D → Tape) (same : ∀ z, ¬ t.schedule.domain i z → f z = g z) :
    t.schedule.frozen i f = t.schedule.frozen i g := by
  funext z
  by_cases hz : t.schedule.domain i z
  · simp [Schedule.frozen,HayateFiatShamir.refresh,hz]
  simp [Schedule.frozen,HayateFiatShamir.refresh,hz,same z hz]

theorem atInput (unique : Function.Injective bytes) (bad : stopped bytes t i f l) :
    stop (prior bytes (t.schedule.frozen i f) (t.query i f l)) (f (t.query i f l)) := by
  rcases bad with fail|⟨j,lt,pair,fail⟩
  · exact Or.inl fail
  have h : ∃ z, adjacent (bytes z) (bytes (t.query i f l)) := ⟨_,pair⟩
  have eq : h.choose = t.query j f l := unique (previous h.choose_spec pair)
  have off : ¬ t.schedule.domain i (t.query j f l) := by
    change t.tag (t.query j f l) ≠ some i
    rw [Transcript.query,t.tagged]
    exact fun h => lt.ne (Option.some.inj h)
  rw [prior,dite_eq_left h,eq,Schedule.frozen,HayateFiatShamir.outside _ _ _ _ off]
  exact fail

section Role
variable {X Y : Type} {r d g j n : ℕ} {xs ys : List Bool}
    (u : Transcript D W (calls j n d bs xs ys)) (v : Role r d g j n bs X Y xs ys)

theorem retry
    (pair : ∀ k : Fin (j+1), adjacent (bytes (u.query (first k) f l))
      (bytes (u.query (second k) f l)))
    (legal : ∀ k a, publicRow (List.ofFn
      (((v.registry (v.play.run (u.schedule.raw f l)).x).data.tasks k).table a)))
    (fail : HayateGrand.retry (v.registry (v.play.run (u.schedule.raw f l)).x).data.tasks
      (v.play.run (u.schedule.raw f l)).out.coins) :
    ∃ k : Fin (j+1), stopped bytes u (second k) f l := by
  obtain ⟨k,h⟩ := fail
  rw [HayatePositions.pair] at h
  exact ⟨k,reciprocal bytes u _ f l _ (legal k) (first k) (Nat.lt_succ_self _) (pair k) h⟩

end Role

variable (p : Plan D W ms ks)

/-- For a child that is actually used, the later parent request
    contains the relevant earlier seed. The two headers at potentially
    overlapping positions contain the earlier and later seeds. -/
def matchedAt (i : Fin ks.length) (f : D → Tape) (l : Leaf W) :=
  (p.b.position i).1 ≠ .parent →
  let isLookup := (p.b.position i).1 = .lookup
  let draw := if isLookup then p.link.gkr else p.link.pcs
  ∃ old : Seed,
    records (p.encode (draw.pick f l)) (if isLookup then 0 else 1) old ∧
    child (p.encode (p.second.query i f l)) (take (f (draw.pick f l))) ∧
    ∀ j, p.a.position j = p.b.position i → child (p.encode (p.first.query j f l)) old

theorem distinctAt (i : Fin ks.length) (ok : matchedAt p i f l)
    (fresh : ¬ p.link.repeated f l) : ∀ j, p.second.query i f l ≠ p.first.query j f l := by
  intro j eq
  have index : p.a.position j = p.b.position i :=
    (p.link.main.atQuery j f l).symm.trans
      ((congrArg (HayateChildren.index ∘ p.encode) eq.symm).trans (p.link.key.atQuery i f l))
  have phase := p.a.child p.b p.after j i index
  obtain ⟨old,seen,now,before⟩ := ok phase
  have new := header now
  rw [eq,header (before j index)] at new
  have seed := (Option.some.inj new).symm
  apply fresh
  by_cases h : (p.b.position i).1 = .lookup
  · simp only [ite_eq_left h] at seen seed
    exact Or.inl (seed.trans (restores seen).symm)
  simp only [ite_eq_right h] at seen seed
  exact Or.inr (seed.trans (restores seen).symm)

theorem supportedAt (i : Fin ks.length) (ok : matchedAt p i f l)
    (fresh : ¬ p.link.repeated f l) :
    supported (p.second.schedule.domain i) (p.second.query i) f l :=
  HayatePaths.supportedAt p.first p.second p.follows f l (p.link.main.once p.link.key f l)
    i (distinctAt f l p i ok fresh)

end
end FormalProof4FHE.HasteBoots.HayatePartial
