module
public import FormalProof4FHE.HasteBoots.WhirAuxWire

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAuxMask
open WhirGoldFour (K)
open WhirGateWire WhirMultiProof WhirCacheAgreement WhirMerkleCache WhirSharedMachine
open WhirSharedSumcheck (etaTag State)
open WhirPriorScalars (View Ready)
open WhirBatchBridge (Mask packet)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open scoped Classical
noncomputable section

def label := utf8 "WHIR shared ZK mask v1"
def frame (root : Digest) (x : Quartic) :=
  TranscriptFrame.encode ⟨1,label,List.ofFn root ++ scalar x⟩

def readRoot (xs : Input) : Digest :=
  fun j => ((tailBytes 97 xs)[j.val]?).getD 0

def readClaim (xs : Input) := extValue (readScalar (tailBytes 33 xs))

theorem read_root (xs : Input) (d : Digest) (x : Quartic) : readRoot (xs ++ frame d x) = d := by
  have h := payload xs label [] (List.ofFn d ++ scalar x)
  rw [List.nil_append,List.length_append,List.length_ofFn,scalar_size] at h
  funext i
  rw [readRoot,frame,h,List.getElem?_append_left (by simp)]
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

theorem read_claim (xs : Input) (d : Digest) (x : Quartic) :
    readClaim (xs ++ frame d x) = extValue x := by
  have h := payload xs label (List.ofFn d) (scalar x)
  rw [scalar_size] at h
  rw [readClaim,frame,h,read_scalar]

/-- Only root and cache enter GroupProof.data. Opened blocks and authentication
paths are supplied later, at the verifier's actual query positions. -/
def frozenMask (old : Cache) (d : Digest) (x : K) : Mask := ⟨⟨old,d,0,[]⟩,x⟩

def parse {l : ℕ} (xs : Input) (old : Cache) (_ : View l) : Mask :=
  frozenMask old (readRoot xs) (readClaim xs)

theorem parsed {l : ℕ} (xs : Input) (old : Cache) (v : View l) (d : Digest) (x : Quartic) :
    parse (xs ++ frame d x) old v = frozenMask old d (extValue x) := by
  rw [parse,read_root,read_claim]

def Opens (old final : Cache) (d : Digest) :=
  ∀ (ctx : Digest) (blocks : ℕ → Fin 4 → Fin 4 → Raw) (indices : List ℕ) (aux : List Digest),
    Verified (fun i => plain ctx i) blocks final d 15 indices aux →
      ∀ i ∈ indices, word (fun j => plain ctx j) 0 old d 15 i = blocks i

theorem opened {old final : Cache} {d : Digest} (h : Safe old final d 15) : Opens old final d :=
  fun ctx blocks _ _ ok i hi => binding _ blocks 0 (fun j => plain_inj ctx j _ _) h ok i hi

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr : Digest)

theorem protect :
    ∃ exc : Set World, law exc ≤ risk q ∧ ∀ u ∉ exc, ∀ pre post z,
      WhirGamma.completed pr etaTag pre post z (shared u) (history step q start u).2 →
      Opens (oldAt step start q pr etaTag pre u) (cache step start q u) (readRoot pre) := by
  let choose := fun h => readRoot (WhirRowReplay.select pr etaTag step h)
  let e (i : Fin q) := {u | ¬ Safe (cache step start i u) (cache step start q u)
    (choose (history step i start u)) 15}
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · have each (i : Fin q) : law (e i) ≤ (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512) := by
      refine (safety step start i q 15 i.isLt.le (fun h _ => choose h)).trans ?_
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply ENNReal.div_le_div_right
      exact_mod_cast max_le_max i.isLt.le (by decide : 2^(15+1)-1 ≤ 2^16)
    simpa only [WhirCacheAgreement.risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => each i)
  intro u out pre post z done
  obtain ⟨i,hp,eq⟩ := probe_prefix step start q pr etaTag pre u
    (WhirGamma.completed_observed step start pr q done).1
  apply opened
  by_contra h
  apply out
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  simp only [e,choose,Set.mem_ofPred_eq,hp,← eq]
  exact h

open WhirAuxWire (Context Proof Path firstInput data instanceAt)
open WhirGateLoop (Checks result)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirOodBinding (Auxiliary Chain)
open WhirEtaBase (Extraction cross)

variable {r n m k g : ℕ} [NeZero k] (s : Context r n m k)

theorem sound (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q ∧ ∀ u ∉ exc,
      WhirAuthenticatedChain.All step start q slots u ∧
      ∀ (proof : Proof k) (path : Path pr s u (history step q start u).2 proof) (priorView : View r),
        let pe := path.c ++ path.later
        let old := oldAt step start q pr etaTag pe u
        ∀ (before : Input) (root : Digest) (x : Quartic), pe = before ++ frame root x →
        Opens old (cache step start q u) root ∧
        let pack := packet (s.roots (firstInput pr s proof path)) old (data pr s proof path priorView)
          path.beta (frozenMask old root (extValue x))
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
  obtain ⟨e,se,he⟩ := WhirAuxWire.sound pr s step start q parse aux slots hq threshold
  obtain ⟨f,sf,hf⟩ := protect step start q pr
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro u out
  obtain ⟨auth,h⟩ := he u (fun x => out (.inl x))
  refine ⟨auth,?_⟩
  intro proof path priorView pe old before root x eq
  have opens : Opens old (cache step start q u) (readRoot pe) :=
    hf u (fun x => out (.inr x)) _ _ _ path.fourth
  have rootEq : readRoot pe = root := by rw [eq,read_root]
  have claimEq : readClaim pe = extValue x := by rw [eq,read_claim]
  rw [rootEq] at opens
  refine ⟨opens,?_⟩
  have usePath := h proof path priorView
  change readRoot (path.c ++ path.later) = root at rootEq
  change readClaim (path.c ++ path.later) = extValue x at claimEq
  dsimp only [parse] at usePath
  rw [rootEq,claimEq] at usePath
  dsimp only [old,pe]
  exact usePath

end
end FormalProof4FHE.HasteBoots.WhirAuxMask
