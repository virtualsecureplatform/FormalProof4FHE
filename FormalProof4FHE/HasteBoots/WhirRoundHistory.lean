module
public import FormalProof4FHE.HasteBoots.WhirRoundExecuted

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundHistory
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history)
open WhirStoppedCache (frozenCache)
open WhirMultiProof (Cache)
open WhirRoundReceipt (scalar)
open WhirRootReader (digest)
open WhirRoundCascade (Fixed prior)
open WhirForkExecution (Passed split returned sampled)
open WhirProofLoop (execute Record post challenges)
open WhirPublicRounds (Poly)
open WhirRoundUnpack (trim trim_eq prior_eq)
open WhirProofRounds (exchange Message Reply afterPoint draw)
open WhirRowReplay (stride)
open WhirOodBinding (pointTag)
open WhirJointQueries (queryInput)
noncomputable section

variable (pr : Digest) (round : ℕ)

/-- Strip a run of fold frames and receipts, working back from its end. -/
def rewind : ℕ → ℕ → Input → Input
  | 0, _, xs => xs
  | h+1, j, xs => prior pr round j (rewind h (j+1) xs)

def decode : (h : ℕ) → ℕ → Input → Cache → Fin h → K
  | 0, _, _, _ => Fin.elim0
  | h+1, j, xs, old =>
    Fin.cons (scalar old (digest (rewind pr round h (j+1) xs))) (decode h (j+1) xs old)

variable {h fuel j : ℕ} {u : World} {log : List Observation}
    {msg : Fin h → Poly} {pre : Input} {sigma : K} {out : Record h}

theorem rewind_eq (ok : Passed u log (execute pr round fuel h msg j pre sigma) out) :
    rewind pr round h j (post h out pre) = pre := by
  induction h generalizing pre sigma j with
  | zero => rfl
  | succ h ih =>
    rw [execute] at ok
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured u ok).2
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    simp only [post,Fin.cons_zero,Fin.tail_cons]
    rw [rewind,ih tail,prior,prior_eq (sampled pr fuel hx)]
    exact trim_eq (List.prefix_append _ _) (by rw [List.length_append,WhirAlphaPlan.size])

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)

def Recorded (h j : ℕ) (u : World) (xs : Input) (α : Fin h → K) :=
  ∃ fuel msg pre sigma out,
    Passed u (history step q start u).2 (execute pr round fuel h msg j pre sigma) out ∧
    xs = post h out pre ∧ α = challenges out

theorem fixed (h j : ℕ) :
    Fixed step start q (decode pr round h j) (Recorded pr round step start q h j)
      ((h : ENNReal) * WhirCacheAgreement.risk q) := by
  induction h generalizing j with
  | zero =>
    intro pick
    refine ⟨∅,by simp,?_⟩
    intro _ _ _ _ _ _
    funext i
    exact Fin.elim0 i
  | succ h ih =>
    intro pick
    obtain ⟨e,se,ok⟩ := ih (j+1) pick
    obtain ⟨d,sd,held⟩ := WhirRoundReceipt.protect step start q
      (fun x => digest (rewind pr round h (j+1) (pick x))) 0 (by decide)
    refine ⟨e ∪ d,(measure_union_le _ _).trans ((add_le_add se sd).trans ?_),?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul]
    rintro u outside key seen _ ⟨f,m,ys,s,r,run,eq,rfl⟩
    rw [execute] at run
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured u run).2
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    simp only [post,Fin.cons_zero,Fin.tail_cons] at eq
    have back : rewind pr round h (j+1) (pick key) = x.1 := by
      rw [eq,rewind_eq pr round tail]
    have safe := held u (fun a => outside (.inr a)) key seen
    rw [back] at safe
    have restEq := ok u (fun a => outside (.inl a)) key seen (challenges xs)
      ⟨f,_,_,_,xs,tail,eq,rfl⟩
    rw [decode,back,WhirRoundReceipt.completed step start q (sampled pr f hx) safe,restEq]
    funext i
    cases i using Fin.cases <;> simp [challenges]

def queryPost (t : ℕ) (x : Input) :=
  let eval := WhirTicketReplay.beforeSeed (WhirRoundTerminal.decode t x)
  let after := trim eval (17+(utf8 "WHIR ood eval v1").length +
    ((WhirGateWire.ordinal (round+1)).length + 33))
  let key := trim after (stride pr pointTag)
  trim key (17+(utf8 "WHIR round root v1").length + ((WhirGateWire.ordinal (round+1)).length + 64))

theorem query_eq {b t g : ℕ} {m : Message} {reply : Reply}
    (ok : Passed u log (exchange pr round fuel b t g m pre) reply) :
    queryPost pr round t (queryInput reply.queries.seed m.nonce t) = pre := by
  obtain ⟨z,hz,rest⟩ := split ok
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨gamma,_,ret⟩ := split rest
  obtain rfl := returned ret
  have strip : trim (afterPoint pr round m z.1).input
      (17+(utf8 "WHIR ood eval v1").length + ((WhirGateWire.ordinal (round+1)).length + 33)) = z.1 := by
    apply trim_eq (List.prefix_append _ _)
    simp only [List.length_append,TranscriptFrame.encode_length,WhirGateWire.scalar_size]
  dsimp only [queryPost]
  rw [WhirRoundTerminal.decoded _ _ _ (WhirAttemptKey.checked ha),
    (WhirProofRounds.drawn ha).1,WhirRoundUnpack.seed_prior,strip,prior_eq (sampled pr fuel hz)]
  apply trim_eq (List.prefix_append _ _)
  simp only [List.length_append,TranscriptFrame.encode_length,List.length_ofFn]

theorem exposed {b t g : ℕ} {m : Message} {reply : Reply} (pos : 0 < t)
    (ok : Passed u log (exchange pr round fuel b t g m pre) reply) :
    let x := queryInput reply.queries.seed m.nonce t
    log.any (WhirSharedMachine.exposed x) = true ∧
      WhirRoundExposure.indices b t x u = reply.queries.unique := by
  obtain ⟨z,_,rest⟩ := split ok
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨gamma,_,ret⟩ := split rest
  obtain rfl := returned ret
  refine ⟨WhirRoundTerminal.read t pos ha,?_⟩
  dsimp only [WhirProofRounds.Queries.unique]
  rw [WhirRoundExposure.positions,(WhirProofRounds.drawn ha).2.2.2.1]

end
end FormalProof4FHE.HasteBoots.WhirRoundHistory
