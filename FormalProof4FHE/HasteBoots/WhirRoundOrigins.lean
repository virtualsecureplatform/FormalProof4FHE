module
public import FormalProof4FHE.HasteBoots.WhirRoundSources

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundOrigins
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirRoundBinding (Source)
open WhirGoldFour (K)
open WhirSharedPath (Instance suffix)
open WhirGroupSlots (Table Accepted)
open WhirSharedMachine (history shared)
open WhirSharedSumcheck (etaTag gammaTag)
open WhirRoundCascade (Fixed)
open WhirRoundUnpack (trim trim_eq prior_eq beforeQueries beforeQueries_eq)
open WhirRowReplay (stride)
open WhirRootReader (digest)
open WhirOodBinding (pointTag)
open WhirProofRounds (exchange Message Reply afterPoint)
open WhirForkExecution (Passed split returned sampled)
open scoped Classical
noncomputable section

theorem size (inst : Instance) {tab : Table} (ok : Accepted inst.groups tab) :
    (suffix inst).length =
      (17 + WhirInstanceFrame.label.length + 721) + (17 + WhirAuxMask.label.length + (64+33)) := by
  simp only [suffix,WhirSharedPath.bytes,WhirInstanceFrame.frame,WhirAuxMask.frame,
    List.length_append,TranscriptFrame.encode_length,WhirInstanceFrame.payload_len ok,
    List.length_ofFn,WhirGateWire.scalar_size]

def Framed (xs : Input) (i : Instance) :=
  ∃ (tab : Table) (pre : Input), Accepted i.groups tab ∧ xs = pre ++ suffix i

theorem unique {xs : Input} {i j : Instance} (a : Framed xs i) (b : Framed xs j) :
    i.commitments = j.commitments ∧ i.maskRoot = j.maskRoot := by
  obtain ⟨tab,pre,hi,rfl⟩ := a
  obtain ⟨tab',pre',hj,eq⟩ := b
  have len := congrArg List.length eq
  rw [List.length_append,List.length_append,size i hi,size j hj] at len
  have same := (List.append_inj eq (Nat.add_right_cancel len)).2
  refine ⟨(WhirInstanceFrame.inject hi hj same).1,?_⟩
  have roots := congrArg WhirAuxMask.readRoot same
  rwa [suffix,suffix,WhirAuxMask.read_root,WhirAuxMask.read_root] at roots

def base (xs : Input) (eta : K) : Source 0 :=
  if h : ∃ i, Framed xs i then .base h.choose.commitments h.choose.maskRoot eta
  else .extension 0 (fun _ => 0) (fun _ => 0)

theorem base_eq {xs : Input} {i : Instance} (h : Framed xs i) (eta : K) :
    base xs eta = .base i.commitments i.maskRoot eta := by
  have yes : ∃ j, Framed xs j := ⟨i,h⟩
  obtain ⟨hc,hm⟩ := unique yes.choose_spec h
  rw [base,dite_eq_left yes,hc,hm]

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
    (pr : Digest)

def initial (u : World) (post : Input) (s : Source 0) :=
  ∃ (i : Instance) (xs : Input) (eta : K), Framed xs i ∧
    WhirGamma.completed pr etaTag xs post eta (shared u) (history step q start u).2 ∧
    s = .base i.commitments i.maskRoot eta

theorem first :
    Fixed step start q (fun post old => base (trim post (stride pr etaTag))
      (WhirRoundReceipt.scalar old (digest post))) (initial step start q pr)
      (WhirCacheAgreement.risk q) := by
  intro pick
  obtain ⟨e,se,held⟩ := WhirRoundReceipt.protect step start q (fun x => digest (pick x)) 0 (by decide)
  refine ⟨e,se,?_⟩
  rintro u outside x seen _ ⟨i,xs,eta,h,done,rfl⟩
  dsimp only
  rw [prior_eq done,WhirRoundReceipt.completed step start q done (held u outside x seen),base_eq h]

def recoverRoot (round t : ℕ) (post : Input) :=
  let eval := beforeQueries t (trim post (stride pr gammaTag))
  let n := 17+(utf8 "WHIR ood eval v1").length + ((WhirGateWire.ordinal (round+1)).length + 33)
  digest (trim (trim eval n) (stride pr pointTag))

theorem root_eq {u : World} {log : List Observation} {round fuel b t g : ℕ}
    {msg : Message} {pre : Input} {reply : Reply}
    (ok : Passed u log (exchange pr round fuel b t g msg pre) reply) :
    recoverRoot pr round t reply.post = msg.nextRoot := by
  obtain ⟨z,hz,rest⟩ := split ok
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨gamma,hg,ret⟩ := split rest
  obtain rfl := returned ret
  have strip : trim (afterPoint pr round msg z.1).input
      (17+(utf8 "WHIR ood eval v1").length + ((WhirGateWire.ordinal (round+1)).length + 33)) = z.1 := by
    apply trim_eq (List.prefix_append _ _)
    simp only [List.length_append,TranscriptFrame.encode_length,WhirGateWire.scalar_size]
  dsimp only [recoverRoot]
  rw [prior_eq (sampled pr fuel hg),beforeQueries_eq ha,strip,
    prior_eq (sampled pr fuel hz),WhirRootReader.digest_eq]

variable (ctx : Digest) (i : Fin 4) (round t : ℕ)

def previous (u : World) (post : Input) (s : Source i) :=
  ∃ fuel b g msg pre reply,
    Passed u (history step q start u).2 (exchange pr round fuel b t g msg pre) reply ∧
    post = reply.post ∧ s = .extension i ctx msg.nextRoot

theorem later :
    Fixed step start q (fun post _ => Source.extension i ctx (recoverRoot pr round t post))
      (previous step start q pr ctx i round t) 0 := by
  intro pick
  refine ⟨∅,by simp,?_⟩
  rintro u _ x _ _ ⟨fuel,b,g,msg,pre,reply,ok,eq,rfl⟩
  dsimp only
  rw [eq,root_eq pr ok]

end
end FormalProof4FHE.HasteBoots.WhirRoundOrigins
