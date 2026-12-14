module
public import FormalProof4FHE.HasteBoots.WhirGatePlan

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAuxWire
open WhirGoldFour (K)
open WhirGateWire WhirGateLoop WhirGatePlan WhirGateLayout
open WhirStageWeights (Other)
open WhirGamma WhirSharedMachine WhirRowReplay WhirPriorScalars
open WhirAuxBatch (linTag foldTag betaTag)
open WhirMultiProof (Quartic array array_len extValue)
open WhirStageReplay (Trace earlyView midView)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
noncomputable section

variable {r k n m : ℕ} (pr : Digest)

def multTag := utf8 "HasteBoots AuxZkBatch mult tilde claims v1"
def crossTag := utf8 "AuxZkBatch cross evals v1"
def multSize := 17 + multTag.length + 66
def crossSize := 17 + crossTag.length + 397

abbrev Pair := Fin 2 → Quartic
abbrev Cross := Fin 12 → Quartic

def multFrame (p : Pair) := TranscriptFrame.encode ⟨1,multTag,array scalar p⟩
def crossFrame (x : Cross) :=
  TranscriptFrame.encode ⟨1,crossTag,NativeUsizeMessage.encode 12 ++ array scalar x⟩

theorem lengths (p : Pair) (x : Cross) :
    (multFrame p).length = multSize ∧ (crossFrame x).length = crossSize := by
  simp only [multFrame,crossFrame,TranscriptFrame.encode_length,List.length_append,array_len scalar scalar_size]
  exact ⟨rfl,rfl⟩

def tailValues (d : ℕ) (xs : Input) : Fin d → K :=
  fun i => extValue (readScalar (chunk 33 i.val (tailBytes (d*33) xs)))

theorem decode_tail {d : ℕ} (pre label header : Input) (p : Fin d → Quartic) :
    tailValues d (pre ++ TranscriptFrame.encode ⟨1,label,header ++ array scalar p⟩) =
      fun i => extValue (p i) := by
  have h := payload pre label header (array scalar p)
  rw [array_len scalar scalar_size] at h
  funext i
  rw [tailValues,h,chunk_array scalar scalar_size,read_scalar]

structure Context (r n m k : ℕ) where
  start : ℕ
  old : Fin r → Request
  roots : Input → WhirCacheAgreement.Commitments
  circuit : Input → View r → Circuit n m k
  br : Input → View r → ℕ → K
  ks : Input → View r → ℕ → K

variable (s : Context r n m k)

def L := s.start + multSize
def B := startZ pr (L s) k + k * delta pr + endSize
def C := B pr s + stride pr foldTag + crossSize

def other (xs : Input) (v : View r) (p : Fin 2 → K) (x : Fin 12 → K) : Other :=
  ⟨s.br xs v,s.ks xs v,p 0,p 1,x⟩

def setup : Setup r n m k :=
  ⟨L s,C pr s,s.old,s.roots,s.circuit,fun xs v =>
    let early := xs.take (L s)
    other s early (back pr s.old (L s) (prior k v)) (tailValues 2 early) (tailValues 12 xs)⟩

structure Proof (k : ℕ) where
  mult : Pair
  batch : Batch k
  cross : Cross

structure Path (w : World) (obs : List Observation) (p : Proof k) where
  child : Input
  a : Input
  gateBytes : Input
  b : Input
  c : Input
  later : Input
  post : Input
  lin : K
  fold : K
  beta : K
  eta : K
  len : child.length = s.start
  first : completed pr linTag (child ++ multFrame p.mult) a lin (shared w) obs
  gates : Run p.batch pr w obs a (a ++ gateBytes)
  second : completed pr foldTag (a ++ gateBytes) b fold (shared w) obs
  third : completed pr betaTag (b ++ crossFrame p.cross) c beta (shared w) obs
  fourth : completed pr WhirSharedSumcheck.etaTag (c ++ later) post eta (shared w) obs

variable {w : World} {obs : List Observation} (p : Proof k) (t : Path pr s w obs p)

theorem lin_length : (t.child ++ multFrame p.mult).length = L s := by
  rw [List.length_append,t.len,(lengths p.mult p.cross).1]
  rfl

include s in
theorem bound : k ≤ 12 := rounds (s.circuit [] (fun _ => 0)).capacity

theorem fold_length : (t.a ++ t.gateBytes).length = B pr s := by
  have h := (receipt t.first).1
  rw [lin_length pr s p t] at h
  exact last_len p.batch t.gates h (bound s)

theorem beta_length : (t.b ++ crossFrame p.cross).length = C pr s := by
  rw [List.length_append,(receipt t.second).1,fold_length pr s p t,(lengths p.mult p.cross).2]
  rfl

def trace : Trace pr w obs (L s) (B pr s) (C pr s) :=
  ⟨t.child ++ multFrame p.mult,t.a,t.gateBytes,t.b,crossFrame p.cross,t.c,t.later,t.post,
    t.lin,t.fold,t.beta,t.eta,lin_length pr s p t,fold_length pr s p t,beta_length pr s p t,
    t.first,t.second,t.third,t.fourth⟩

def firstInput := t.child ++ multFrame p.mult

theorem mid : (t.a ++ t.gateBytes).take (L s) = firstInput pr s p t :=
  truncate_at ((receipt t.first).2.trans (List.prefix_append _ _)) (lin_length pr s p t)

theorem pre_beta : (t.b ++ crossFrame p.cross).take (L s) = firstInput pr s p t :=
  truncate_at ((receipt t.first).2.trans ((List.prefix_append _ t.gateBytes).trans
    ((receipt t.second).2.trans (List.prefix_append _ _)))) (lin_length pr s p t)

theorem leB : L s ≤ B pr s := by
  unfold B startZ atR startR
  omega

theorem leC : B pr s ≤ C pr s := by unfold C; omega

variable (v : View r)

def inputs := back pr s.old (L s) v
def instanceAt := s.circuit (firstInput pr s p t) (inputs pr s v)
def remaining := other s (firstInput pr s p t) (inputs pr s v)
    (fun i => extValue (p.mult i)) (fun i => extValue (p.cross i))

theorem project :
    back pr s.old (L s) (prior k
      (back pr (plan pr (L s) k s.old) (C pr s) (view p.batch v))) = inputs pr s v := by
  have le := (leB pr s).trans (leC pr s)
  funext i
  simp only [inputs,back,WhirGatePlan.prior,plan,WhirGatePlan.view,assemble,oi,Fin.cons_succ,Fin.append_right]
  split
  · rename_i h
    exact ite_eq_left (h.trans le)
  · rfl

theorem other_eq : (setup pr s).other (t.b ++ crossFrame p.cross)
    (back pr (plan pr (L s) k s.old) (C pr s) (view p.batch v)) = remaining pr s p t v := by
  have mh : tailValues 2 (firstInput pr s p t) = fun i => extValue (p.mult i) :=
    decode_tail t.child multTag [] p.mult
  have ch : tailValues 12 (t.b ++ crossFrame p.cross) = fun i => extValue (p.cross i) :=
    decode_tail t.b crossTag (NativeUsizeMessage.encode 12) p.cross
  simp only [setup,pre_beta pr s p t,project pr s p v,mh,ch]
  rfl

variable [NeZero k]

def data := WhirStageWeights.data (book (instanceAt pr s p t v))
    (terminal (instanceAt pr s p t v) (result p.batch)) (remaining pr s p t v) t.lin t.fold

theorem data_eq : WhirStageReplay.values pr (stage pr (setup pr s)) (trace pr s p t)
    (view p.batch v) = data pr s p t v := by
  have size := (receipt t.first).1
  rw [lin_length pr s p t] at size
  have raw := restored pr p.batch t.gates (setup pr s) size (bound s) (leC pr s) v
  have orig := original pr p.batch (setup pr s) v (leB pr s) (leC pr s)
  let st := stage pr (setup pr s)
  let earlier := earlyView pr st (view p.batch v)
  have eq : (WhirGatePlan.layout pr (setup pr s)).circuit (firstInput pr s p t) earlier =
      instanceAt pr s p t v := congrArg (s.circuit (firstInput pr s p t)) orig
  let c := (WhirGatePlan.layout pr (setup pr s)).circuit
  change WhirStageWeights.data (book (c (firstInput pr s p t) earlier))
    (terminal (c ((t.a ++ t.gateBytes).take (L s)) earlier)
      (result (parse pr (setup pr s) (t.a ++ t.gateBytes) (midView pr st (view p.batch v)))))
    ((setup pr s).other (t.b ++ crossFrame p.cross)
      (back pr (plan pr (L s) k s.old) (C pr s) (view p.batch v))) t.lin t.fold = _
  change c (firstInput pr s p t) earlier = _ at eq
  rw [mid pr s p t,eq,other_eq pr s p t v]
  unfold st
  rw [raw]
  rfl

open WhirGateCubic (Correct)
open WhirSharedSumcheck (State etaTag)
open WhirCacheAgreement (oldAt)
open WhirOodBinding (Auxiliary Chain)
open WhirBatchBridge (Mask packet)
open WhirEtaBase (Extraction cross)
open WhirMultiProof (Cache mixed)
open MeasureTheory

variable {g : ℕ} {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (mask : Input → Cache → View (count r k+3) → Mask)

theorem sound (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n ∧ ∀ u ∉ exc,
      WhirAuthenticatedChain.All step start q slots u ∧
      ∀ (proof : Proof k) (path : Path pr s u (history step q start u).2 proof) (priorView : View r),
        let pe := path.c ++ path.later
        let old := oldAt step start q pr etaTag pe u
        let full := Fin.cons path.beta (Fin.cons path.fold (Fin.cons path.lin (view proof.batch priorView)))
        let pack := packet (s.roots (firstInput pr s proof path)) old (data pr s proof path priorView)
          path.beta (mask pe old full)
        let c := instanceAt pr s proof path priorView
        Ready pr pe s.old u priorView → Checks proof.batch →
        WhirCacheAgreement.All (s.roots (firstInput pr s proof path)) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = pack.weight → state.sigma = WhirAuxLinear.combine pack.claims path.eta →
          Chain step start q aux u ⟨aux.first.src (mixed pack.base pack.mask pack.ctx path.eta),state⟩ →
          ∃ ext : Extraction (pack.frame aux.first.toConfig),
            (cross ext pack.weights pack.sent).actual = pack.sent ∧
            ((terminal c (result proof.batch)).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by
  obtain ⟨e,se,he⟩ := WhirGatePlan.sound pr (setup pr s) step start q mask aux slots hq threshold
  refine ⟨e,se,?_⟩
  intro u out
  obtain ⟨auth,h⟩ := he u out
  refine ⟨auth,?_⟩
  intro proof path priorView pe old full pack c ready ok
  have applied := h (trace pr s proof path) priorView proof.batch ready ok path.gates
  rw [data_eq pr s proof path priorView] at applied
  exact applied

end
end FormalProof4FHE.HasteBoots.WhirAuxWire
