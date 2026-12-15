module
public import FormalProof4FHE.HasteBoots.WhirRoundReceipt

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundUnpack
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkExecution (Passed split returned sampled)
open WhirProofRounds (Final commit Message Reply exchange afterPoint draw Queries drawn)
open WhirJointQueries (Nonce seedPhase queryInput)
open WhirGateLoop (receipt)
open WhirRowReplay (stride)
open WhirSharedSumcheck (alphaTag gammaTag)
open WhirOodBinding (pointTag)
open WhirGateWire (ordinal scalar_size)
open WhirRoundTerminal (decode decoded)
open WhirTicketReplay (beforeSeed)
open WhirGoldFour (K)
open WhirProofLoop (Record execute post challenges)
open WhirPublicRounds (Poly frame)
open WhirSharedMachine (shared)
noncomputable section

def trim (xs : Input) (n : ℕ) := xs.take (xs.length - n)

theorem trim_eq {pre xs : Input} {n : ℕ} (sub : pre <+: xs)
    (len : xs.length = pre.length+n) : trim xs n = pre := by
  rw [trim,len,Nat.add_sub_cancel]
  exact (List.prefix_iff_eq_take.mp sub).symm

variable {pr : Digest} {u : World} {log : List Observation} {fuel : ℕ}

theorem prior_eq {tag pre out : Input} {z : K}
    (h : WhirGamma.completed pr tag pre out z (shared u) log) :
    trim out (stride pr tag) = pre :=
  trim_eq (receipt h).2 (receipt h).1

theorem seed_prior (tr : Transcript) (u : World) :
    beforeSeed (seedPhase tr u).run.1.2.input = tr.input := by
  have sub : tr.input <+: (seedPhase tr u).run.1.2.input := WhirBlockAccess.bytes _ _ _ _
  rw [beforeSeed,seedPhase,WhirNonceOffsets.bytes,Nat.add_sub_cancel]
  exact (List.prefix_iff_eq_take.mp sub).symm

def cosetKey (t : ℕ) (xs : Input) :=
  trim xs (17+(utf8 "WHIR coset queries v1").length + t*8)

variable {tr : Transcript} {n : Nonce} {g b t : ℕ} {a : Queries}

theorem coset_key (ok : Passed u log (draw tr n g b t) a) :
    cosetKey t a.post.input = queryInput a.seed n t := by
  rw [cosetKey,(drawn ok).2.2.2.2,challenge_state]
  apply trim_eq (List.prefix_append _ _)
  rw [List.length_append,TranscriptFrame.encode_length,bytes_length]

def beforeQueries (t : ℕ) (xs : Input) := beforeSeed (decode t (cosetKey t xs))

theorem beforeQueries_eq (ok : Passed u log (draw tr n g b t) a) :
    beforeQueries t a.post.input = tr.input := by
  rw [beforeQueries,coset_key ok,decoded _ _ _ (WhirAttemptKey.checked ok),(drawn ok).1,seed_prior]

def evalSize := 17+(utf8 "WHIR ood eval v1").length + ((ordinal 3).length + 33)

theorem eval_eq (msg : Message) (xs : Input) :
    trim (afterPoint pr 2 msg xs).input evalSize = xs := by
  apply trim_eq (List.prefix_append _ _)
  simp only [List.length_append,TranscriptFrame.encode_length,
    scalar_size,evalSize]

def tree (pr : Digest) (xs : Input) :=
  let prev := trim xs (WhirAlphaPlan.width 3 0)
  let eval := beforeQueries 47 (trim prev (stride pr gammaTag))
  WhirRootReader.digest (trim (trim eval evalSize) (stride pr pointTag))

theorem tree_eq {msg : Message} {pre : Input} {reply : Reply}
    (ok : Passed u log (exchange pr 2 fuel 12 47 g msg pre) reply) (p : Poly) :
    tree pr (reply.post ++ frame 3 0 p) = msg.nextRoot := by
  obtain ⟨z,hz,rest⟩ := split ok
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨gamma,hg,ret⟩ := split rest
  obtain rfl := returned ret
  have strip : trim (gamma.1 ++ frame 3 0 p) (WhirAlphaPlan.width 3 0) = gamma.1 :=
    trim_eq (List.prefix_append _ _) (by rw [List.length_append,WhirAlphaPlan.size])
  dsimp only [tree]
  rw [strip,prior_eq (sampled pr fuel hg),beforeQueries_eq ha,eval_eq,
    prior_eq (sampled pr fuel hz),WhirRootReader.digest_eq]

def terminalPost (t : ℕ) (x : Input) :=
  trim (beforeSeed (decode t x)) (17+(utf8 "WHIR final poly v1").length +
    ((NativeUsizeMessage.encode 64).length + 64*33))

theorem terminalPost_key (t : ℕ) (tr : Transcript) (p : Final) (u : World) :
    terminalPost t (WhirRoundTerminal.key t tr p u) = tr.input := by
  rw [terminalPost,WhirRoundTerminal.key,decoded _ _ _ (WhirAttemptKey.valid _ _),seed_prior]
  apply trim_eq (List.prefix_append _ _)
  simp only [List.length_append,TranscriptFrame.encode_length,
    WhirMultiProof.array_len WhirGateWire.scalar scalar_size p.poly]

theorem last {msg : Fin 1 → Poly} {pre : Input} {sigma : K} {r : Record 1}
    (h : Passed u log (execute pr 3 fuel 1 msg 0 pre sigma) r) :
    let input := pre ++ frame 3 0 (msg 0)
    let final := post 1 r pre
    trim final (stride pr alphaTag) = input ∧
    WhirGamma.completed pr alphaTag input final (challenges r 0) (shared u) log := by
  rw [execute] at h
  obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured u h).2
  obtain ⟨xs,_,ret⟩ := split rest
  obtain rfl := returned ret
  have done := sampled pr fuel hx
  exact ⟨prior_eq done,done⟩

end
end FormalProof4FHE.HasteBoots.WhirRoundUnpack
