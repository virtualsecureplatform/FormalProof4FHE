module
public import FormalProof4FHE.HasteBoots.WhirTrialReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTrialBuilder
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirJointQueries (Seed Nonce seedPhase)
open WhirCausalTrial (Covered)
open WhirTrialReplay (Build pick prior)
open WhirTicketReplay (point beforeSeed polynomial)
open WhirKeyCache (Selectors Decoded decode)
open WhirSharedMachine (seen history shared)
open WhirStoppedCache (frozenCache)
open WhirForkExecution (Check Passed split returned sampled)
open WhirOodBinding (Edge Root)
open WhirProofLoop (Word Stage Output execute post after roundProgram challenges)
open WhirProofRounds (key Message exchange Reply Final commit target)
open WhirTotalView (view ready)
open WhirHistoryView (pooled)
open WhirNonceLocator (Locator Correct)
open WhirFoldTransfer (Attempt)
open WhirMultiProof (extValue)
open WhirSharedSumcheck (State etaTag)
open WhirPriorScalars (Request)
open WhirAlphaPlan (plan)
noncomputable section

variable {S R : Type} {N b k d t g fuel : ℕ} (step : S → OracleMachine.Command S R)
    (start : S) (q : ℕ) (pr ctx : Digest) (sel : Selectors)
    (offset : ℕ) (loc : Locator N) (round : ℕ)
    (src : Decoded → K → Word b k) (dst : Decoded → Root d)

def etaPlan : Fin 1 → Request := fun _ => ⟨etaTag,offset⟩

def selected (root : Root d) (z y : K) :=
  WhirBooleanRows.decode d (WhirOodBinding.select d root.book z y).coeff

def build : Build b k := fun s n c u =>
  let xs := s.2.input
  let l := loc.offset (loc.locate xs)
  let pos := WhirSchedule.position pr round k l
  ⟨s,n,src c (view pr xs (etaPlan offset) u 0),
    view pr xs (plan pr round k 0 l) u,
    selected (dst c) (view pr xs (point pos) u 0) (WhirShiftBytes.evaluation pr round pos xs)⟩

def last : Build 13 1 := fun s n c u =>
  let xs := s.2.input
  ⟨s,n,c.third,view pr xs (plan pr 3 1 0 (loc.offset (loc.locate xs))) u,polynomial xs⟩

def attempt (stage : Stage k) (o : Output k) (word : Word b k) (root : Root d) : Attempt b k :=
  ⟨o.reply.queries.seed,stage.msg.nonce,word,challenges o.trace,
    selected root o.reply.z (extValue stage.msg.ood)⟩

def localData (u : World) (x : Input) :=
  decode pr ctx sel x (frozenCache step start q x u)

variable {u : World} {pre : Input} {w : Word b k} {log : List Observation}

theorem sub {m : Message} {r : Reply}
    (ok : Passed u log (exchange pr round fuel b t g m pre) r) :
    key round m pre <+: beforeSeed r.queries.seed.2.input := by
  obtain ⟨_,hp,rest⟩ := split ok
  obtain ⟨_,ha,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  rw [(WhirProofRounds.drawn ha).1,prior]
  exact (WhirGateLoop.receipt (sampled pr fuel hp)).2.trans (List.prefix_append _ _)

def Source (pre : Input) (u : World) (word : Word b k) :=
  ∀ x xs : Input, pre <+: x → pre <+: xs → seen step x q start u = true →
    src (localData step start q pr ctx sel u x) (view pr xs (etaPlan offset) u 0) = word

def Destination (pre : Input) (u : World) (root : Root d) :=
  ∀ x : Input, pre <+: x → seen step x q start u = true →
    dst (localData step start q pr ctx sel u x) = root

theorem cover {edge : Edge S R q b k d t g} {state : State K} {stage : Stage k}
    {o : Output k} {opening : List ℕ → Check Unit} {root : Root d}
    (safe : u ∉ WhirSeedPrefix.bad step start q 32) (good : u ∉ WhirTotalView.bad)
    (num : WhirSeedTiming.counts t) (profile : edge.profile = pr)
    (ok : Passed u (history step q start u).2 (roundProgram round fuel q edge state pre stage opening) o)
    (located : Correct loc pre) (source : Source step start q pr ctx sel offset src pre u w)
    (dest : Destination step start q pr ctx sel dst (key round stage.msg (after pre o)) u root) :
    Covered step start q (pick step start q pr ctx sel (build pr offset loc round src dst) t)
      t (attempt stage o w root) u := by
  have issued := WhirSeedTiming.issued step start q ok
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨r,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  rw [profile] at hx he
  obtain ⟨prefixKey,_,prof,pow,pt,y⟩ := WhirTicketReplay.details pr round he good
  let seed := r.queries.seed
  let x := key round stage.msg (post k xs pre)
  have toX : post k xs pre <+: x := List.prefix_append _ _
  have startX := (WhirAlphaPlan.reads pr round fuel hx).1.trans toX
  have startSeed := startX.trans prefixKey
  obtain ⟨i,len,find⟩ := located
  have chosen := find _ startSeed
  have size : WhirSchedule.position pr round k pre.length = x.length := by
    simp only [x,key,List.length_append,TranscriptFrame.encode_length,List.length_ofFn,
      WhirSchedule.length pr round hx,WhirSchedule.position]
  have alphas : view pr seed.2.input (plan pr round k 0 pre.length) u = challenges xs :=
    WhirBlockAccess.unique (ready _ _ _ _ good)
      (WhirAlphaPlan.ready pr round fuel hx (toX.trans prefixKey))
  refine WhirTrialReplay.covered step start q pr ctx sel _ safe good issued prof num pow ?_
  intro probe lower hit old
  have mid := (sub pr round he).trans lower
  have a := source probe seed.2.input (startX.trans mid) startSeed hit
  have e := dest probe mid hit
  change src (decode pr ctx sel probe old) _ = w at a
  change dst (decode pr ctx sel probe old) = root at e
  filter_upwards [pooled pr seed.2.input (etaPlan offset) good,
    pooled pr seed.2.input (plan pr round k 0 pre.length) good,
    pooled pr seed.2.input (point x.length) good] with m oldView alphaView ptView
  intro v hv
  change build pr offset loc round src dst seed stage.msg.nonce (decode pr ctx sel probe old) v =
    ⟨seed,stage.msg.nonce,w,challenges xs,selected root r.z (extValue stage.msg.ood)⟩
  have chose : loc.locate seed.2.input = i := chosen
  change view pr seed.2.input (point x.length) u 0 = r.z at pt
  change WhirShiftBytes.evaluation pr round x.length seed.2.input = _ at y
  simp only [build,chose,len,size,oldView v hv,alphaView v hv,ptView v hv,a,e,alphas,pt,y]

theorem terminal {msg : Fin 1 → WhirPublicRounds.Poly} {out : WhirProofLoop.Record 1}
    {sigma : K} {p : Final} {word : Word 13 1} {ans : WhirProofRounds.Queries}
    (safe : u ∉ WhirSeedPrefix.bad step start q 32) (good : u ∉ WhirTotalView.bad)
    (ok : Passed u (history step q start u).2 (execute pr 3 fuel 1 msg 0 pre sigma) out)
    (draw : Passed u (history step q start u).2
      (WhirProofRounds.draw (commit p ⟨post 1 out pre,pr⟩) p.nonce g 13 34) ans)
    (located : Correct loc pre)
    (source : ∀ x : Input, pre <+: x → seen step x q start u = true →
      (localData step start q pr ctx sel u x).third = word) :
    let s := (seedPhase (commit p ⟨post 1 out pre,pr⟩) u).run.1
    Covered step start q (pick step start q pr ctx sel (last pr loc) 34) 34
      ⟨s,p.nonce,word,challenges out,target p⟩ u := by
  intro s
  have origin := WhirSeedTiming.drawn step start q (by
    simp only [commit,appendBytes,absorb,List.length_append,TranscriptFrame.encode_length]
    omega) draw
  have pow := WhirFirstTouch.seen draw
  rw [(WhirProofRounds.drawn draw).1] at origin pow
  have small := (WhirAlphaPlan.reads pr 3 fuel ok).1
  have postSub : post 1 out pre <+: (commit p ⟨post 1 out pre,pr⟩).input :=
    List.prefix_append _ _
  have subSeed : post 1 out pre <+: s.2.input :=
    postSub.trans (WhirBlockAccess.bytes _ _ _ _)
  obtain ⟨i,len,find⟩ := located
  have chosen := find _ (small.trans subSeed)
  have alphas : view pr s.2.input (plan pr 3 1 0 pre.length) u = challenges out :=
    WhirBlockAccess.unique (ready _ _ _ _ good) (WhirAlphaPlan.ready pr 3 fuel ok subSeed)
  refine WhirTrialReplay.covered step start q pr ctx sel _ safe good origin rfl
    (.inr (.inr (.inr rfl))) pow ?_
  intro probe lower hit old
  change beforeSeed (seedPhase (commit p ⟨post 1 out pre,pr⟩) u).run.1.2.input <+: probe at lower
  rw [prior] at lower
  have a := source probe (small.trans (postSub.trans lower)) hit
  change (decode pr ctx sel probe old).third = word at a
  filter_upwards [pooled pr s.2.input (plan pr 3 1 0 pre.length) good] with m h
  intro v hv
  have poly : polynomial s.2.input = target p := WhirTicketReplay.coefficients _ _ _
  change last pr loc s p.nonce (decode pr ctx sel probe old) v =
    ⟨s,p.nonce,word,challenges out,target p⟩
  simp only [last,chosen,len,h v hv,a,alphas,poly]

end
end FormalProof4FHE.HasteBoots.WhirTrialBuilder
