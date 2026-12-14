module
public import FormalProof4FHE.HasteBoots.WhirProofLoop

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAlphaPlan
open NativeRootMessage (Digest)
open NativeTranscript InputIndexedOracle
open WhirProofLoop (execute post Record challenges)
open WhirGateLoop (record Recorded receipt)
open WhirGateWire (ordinal scalar scalar_size)
open WhirForkExecution (Passed split returned sampled)
open WhirPriorScalars (Ready Request back truncate)
open WhirPublicRounds (Poly frame)
open WhirSharedSumcheck (alphaTag)
open WhirMultiProof (array array_len)
open WhirRowReplay (stride)
open WhirGoldFour (K)
noncomputable section

variable (pr : Digest) (round : ℕ)

def width (j : ℕ) :=
  17 + WhirPublicRounds.tag.length + ((ordinal round).length + (ordinal j).length + 99)

theorem size (j : ℕ) (p : Poly) : (frame round j p).length = width round j := by
  simp only [frame,TranscriptFrame.encode_length,List.length_append,
    array_len scalar scalar_size p,width]

/-- Only the initial length and public counters determine the request positions. -/
def plan : (h : ℕ) → ℕ → ℕ → Fin h → Request
  | 0,_,_ => Fin.elim0
  | h+1,j,l =>
    let pos := l + width round j
    Fin.cons ⟨alphaTag,pos⟩ (plan h (j+1) (pos + stride pr alphaTag))

variable (fuel : ℕ) {u : World} {log : List Observation} {h : ℕ}
    {msg : Fin h → Poly} {j : ℕ} {pre : Input} {sigma : K} {out : Record h}

theorem reads (ok : Passed u log (execute pr round fuel h msg j pre sigma) out) :
    pre <+: post h out pre ∧ ∀ all : Input, post h out pre <+: all →
      ∀ i, Recorded pr u log all alphaTag (plan pr round h j pre.length i).pos
        (challenges out i) := by
  induction h generalizing pre sigma j with
  | zero => exact ⟨List.prefix_refl _,fun _ _ i => Fin.elim0 i⟩
  | succ h ih =>
    rw [execute] at ok
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured u ok).2
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    have draw := sampled pr fuel hx
    obtain ⟨len,sub⟩ := receipt draw
    rw [List.length_append,size] at len
    obtain ⟨inside,records⟩ := ih tail
    simp only [post,Fin.cons_zero,Fin.tail_cons]
    refine ⟨(List.prefix_append _ _).trans (sub.trans inside),?_⟩
    intro all top i
    refine Fin.cases ?_ (fun a => ?_) i
    · simp only [plan,Fin.cons_zero,challenges]
      exact record draw (by rw [List.length_append,size]) (inside.trans top)
    · simp only [plan,Fin.cons_succ,challenges]
      rw [← len]
      exact records all top a

theorem ready (ok : Passed u log (execute pr round fuel h msg j pre sigma) out)
    {all : Input} (top : post h out pre <+: all) :
    Ready pr all (plan pr round h j pre.length) u (challenges out) := by
  have tag : ∀ i, (plan pr round h j pre.length i).tag = alphaTag := by
    clear ok top
    generalize pre.length = l
    induction h generalizing l j with
    | zero => exact fun i => Fin.elim0 i
    | succ h ih =>
      intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · simp [plan]
      · simp only [plan,Fin.cons_succ]
        exact ih (msg := Fin.tail msg) (out := Fin.tail out) _ a
  intro i
  have recd := (reads pr round fuel ok).2 all top i
  rw [← tag i] at recd
  exact WhirGatePlan.from_record pr recd

theorem earlier (ok : Passed u log (execute pr round fuel h msg j pre sigma) out)
    {key : Input} (sub : key <+: post h out pre) :
    let requests := plan pr round h j pre.length
    Ready pr key requests u (back pr requests key.length (challenges out)) := by
  have whole := ready pr round fuel ok (List.prefix_refl _)
  have part := truncate pr whole key.length sub.length_le
  rw [← List.prefix_iff_eq_take.mp sub] at part
  exact part
end
end FormalProof4FHE.HasteBoots.WhirAlphaPlan
