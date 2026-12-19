module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionGroups
public import FormalProof4FHE.HasteBoots.WhirHonestLookupSampler

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionReplay
open InputIndexedOracle (Input World)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGkrLayout (Chain Index Layer)
open WhirGkrExecution (Wires muTag zkTag alphaTag rhoTag)
open WhirLookupRegistration (Setup)
open WhirForkExecution (Step Series scalar)
open WhirHonestLoop (Run parts done)
noncomputable section

structure Event where
  extra : Input
  tag : Input
  value : K

/-- A whole chain in chronological order. The output of each scalar
query, including the absorbed receipt, is the next input. -/
inductive Replay (pr : Digest) (fuel : ℕ) (w : World) :
    Input → List Event → Input → List Observation → Prop
  | nil (pre) : Replay pr fuel w pre [] pre []
  | next {pre mid post x es h t}
      (run : Run w (scalar pr fuel x.tag (pre ++ x.extra)) (mid,x.value) h)
      (rest : Replay pr fuel w mid es post t) :
      Replay pr fuel w pre (x::es) post (h++t)

variable {pr : Digest} {fuel : ℕ} {w : World} {a b c : Input} {xs ys : List Event}
    {p q : List Observation}

theorem one {x : Event}
    (run : Run w (scalar pr fuel x.tag (a ++ x.extra)) (b,x.value) p) :
    Replay pr fuel w a [x] b p := by
  simpa only [List.append_nil] using Replay.next (x := x) run (.nil b)

theorem concat (h : Replay pr fuel w a xs b p) (t : Replay pr fuel w b ys c q) :
    Replay pr fuel w a (xs++ys) c (p++q) := by
  induction h with
  | nil => exact t
  | next run _ ih =>
    rw [List.append_assoc,List.cons_append]
    exact .next run (ih t)

theorem splitAt (h : Replay pr fuel w a (xs++ys) c p) :
    ∃ b l r, Replay pr fuel w a xs b l ∧ Replay pr fuel w b ys c r ∧ p = l ++ r := by
  induction xs generalizing a p with
  | nil => exact ⟨a,[],p,.nil a,h,rfl⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | next run rest =>
      obtain ⟨b,l,r,left,right,rfl⟩ := ih rest
      exact ⟨b,_,r,.next run left,right,(List.append_assoc _ _ _).symm⟩

theorem sameInput (h : Replay pr fuel w a [] b p) : b = a ∧ p = [] := by
  cases h
  exact ⟨rfl,rfl⟩

theorem lengthStep {x : Event}
    (h : Run w (scalar pr fuel x.tag (a ++ x.extra)) (b,x.value) p) :
    b.length = a.length + x.extra.length + WhirRowReplay.stride pr x.tag := by
  have passed := WhirHonestLookupSampler.passed h
  have len := (WhirGateLoop.receipt (WhirForkExecution.sampled pr fuel passed)).1
  simpa only [List.length_append] using len

theorem monotone (h : Replay pr fuel w a xs b p) : a.length ≤ b.length := by
  induction h with
  | nil => exact le_rfl
  | @next a mid post x es head tail run _ ih =>
    have len := lengthStep (a := a) (x := x) run
    omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionReplay
