module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeBatch

@[expose] public section
/-! The three pre-opening phases use the parent product messages,
lookup jobs and active child path, and the final packed gate messages. -/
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

structure Parser (f : Fields task) where
  slot : ℕ
  registry : Registry task.r task.j
  introAt : Statement k → Stream → ℕ → Option f.Intro
  finalAt : Statement k → Stream → ℕ → Option f.Final

namespace Parser
variable (p : Parser f)

def read (c : Statement k) (z : Page) (l : List HayateProfiles.Tape) : Option f.News :=
  let after := l.length - task.xs.length
  let span := (HayateGkr.calls task.j task.n).length
  if l.length < task.xs.length then (p.introAt c (parent z) l.length).map Sum.inl
  else if after < span then
    (mid task.n p.slot z (some p.registry) after).map (fun t => .inr (.inl t))
  else (p.finalAt c (parent z) (after-span)).map (fun t => .inr (.inr t))

def published (a : Setup) (body : task.P) (c : Statement k) (z : Page) (l : List HayateProfiles.Tape) :=
  let after := l.length - task.xs.length
  let span := (HayateGkr.calls task.j task.n).length
  let t := jobs task a body l
  if l.length < task.xs.length then p.introAt c (parent z) l.length = some (f.introAt body l.length)
  else if after < span then
    Provided p.registry.2 (parent z) p.slot t.tasks ∧
      (2*(task.j+1) ≤ after → Sent (child z) p.registry.2.width t.path (after-2*(task.j+1)))
  else p.finalAt c (parent z) (after-span) = some (f.finalAt body (after-span))

theorem parsed (a : Setup) (body : task.P) (c : Statement k) (z : Page) (l : List HayateProfiles.Tape) :
    p.read c z l = some (f.present a body l) ↔ p.published a body c z l := by
  simp only [read,published,Fields.present,List.length_drop]
  split
  · simp [Option.map_eq_some_iff]
  split
  · simp only [Option.map_eq_some_iff,Sum.inr.injEq,Sum.inl.injEq,exists_eq_right,
      middle,Option.some.injEq]
    exact ⟨fun ⟨m,h,d⟩ => h.symm ▸ d, fun d => ⟨_,rfl,d⟩⟩
  simp [Option.map_eq_some_iff]

abbrev Source (k : ℕ) := Page → List HayateProfiles.Tape → Option (Header × Statement k)

def reader (source : Source k) : f.Reader := fun z l =>
  (source z l).bind fun (h,c) => (p.read c z l).map (Prod.mk h)

theorem supplied (source : Source k) (a : Setup) (body : task.P) (z : Page) (l : List HayateProfiles.Tape)
    (h : Header) :
    p.reader source z l = some (h,f.present a body l) ↔
      ∃ c, source z l = some (h,c) ∧ p.published a body c z l := by
  simp [reader,Option.bind_eq_some_iff,Option.map_eq_some_iff,p.parsed]

end Parser

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
