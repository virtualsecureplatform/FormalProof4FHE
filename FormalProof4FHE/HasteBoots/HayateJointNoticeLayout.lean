module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeParser

@[expose] public section
/-! Public layout registration fixes all static maps. The changing
messages are exactly the encoded packed polynomials and the lookup path. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateGkr (Output)
open HayateHistory (Page)
open HayateBranches (announced)
open NativeBatch.Engine.Context (before circuit ReaderConfig)
open Joint.Early (Header Display)
open Circuit Circuit.Replay
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Notice
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {a : Setup}

open HayatePayload (Stream parent child)
open HayateReadPhases (Registry mid middle)
open HayateMultiplicity (Provided)
open HayateGkrMessages (Sent)
variable {f : Fields task}
open HayatePayload (atSlot)
open HayateRepresentable (serial mapped taken)
open HayateReadProducts (start afterMain one common readGate readPrefix readProduct readKeys readGates)
open HayatePackedMessages (Offset Posted)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMessageRead (both pair_eq)
open HayateLocations (Version)

abbrev Outcome (task : Spec i k goal) := Result task.X task.Y task.j task.n

def execute (task : Spec i k goal) (a : Setup) (body : task.P) (raw : List HayateProfiles.Tape) : Outcome task :=
  ((task.role body).play (pool a i 0)).run raw

theorem completed (a : Setup) (body : task.P) (raw : List HayateProfiles.Tape) (j : ℕ)
    (enough : task.xs.length ≤ j) :
    jobs task a body (raw.take j) =
      ((task.role body).registry (execute task a body raw).x).data := by
  erw [jobs,execute,Role.play,serial,serial,mapped,taken _ _ _ enough]

structure Layout (f : Fields task) extends Parser f where
  introSent : task.P → Stream → ℕ → Prop
  finalSent : task.P → Stream → ℕ → Prop
  first : ∀ {body z c xs}, task.register body z c xs → ∀ ys j,
    introAt c ys j = some (f.introAt body j) ↔ introSent body ys j
  last : ∀ {body z c xs}, task.register body z c xs → ∀ ys j,
    finalAt c ys j = some (f.finalAt body j) ↔ finalSent body ys j
  middle : ∀ {body z c xs}, task.register body z c xs →
    Provided registry.2 xs slot ((task.role body).registry z.x).data.tasks

namespace Layout
variable (p : Layout f)

def counts (z : Page) (xs : Stream) :=
  atSlot (parent z) "canonical mult-gkr multiplicities v1" p.slot =
    atSlot xs "canonical mult-gkr multiplicities v1" p.slot

def transmitted (a : Setup) (body : task.P) (raw : List HayateProfiles.Tape)
    (xs : Stream) (z : Page) (j : ℕ) :=
  let after := j-task.xs.length
  let span := (HayateGkr.calls task.j task.n).length
  let t := ((task.role body).registry (execute task a body raw).x).data
  if j < task.xs.length then p.introSent body (parent z) j
  else if after < span then
    p.counts z xs ∧
      (2*(task.j+1) ≤ after → Sent (child z) p.registry.2.width t.path (after-2*(task.j+1)))
  else p.finalSent body (parent z) (after-span)

theorem published {body : task.P} {raw : List HayateProfiles.Tape} {c : Statement k} {xs : Stream}
    {z : Page} {j : ℕ} (size : j ≤ raw.length)
    (reg : task.register body (execute task a body raw) c xs)
    (sent : p.transmitted a body raw xs z j) :
    p.toParser.published a body c z (raw.take j) := by
  simp only [transmitted] at sent
  simp only [Parser.published,List.length_take,min_eq_left size]
  by_cases early : j < task.xs.length
  · rw [ite_eq_left early] at sent ⊢
    exact (p.first reg _ _).mpr sent
  rw [ite_eq_right early] at sent ⊢
  split at sent
  · rename_i h
    rw [ite_eq_left h,completed a body raw j (le_of_not_gt early)]
    refine ⟨?_,sent.2⟩
    obtain ⟨m,eq,h⟩ := p.middle reg
    exact ⟨m,sent.1.trans eq,h⟩
  rename_i h
  rw [ite_eq_right h]
  exact (p.last reg _ _).mpr sent

end Layout

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
