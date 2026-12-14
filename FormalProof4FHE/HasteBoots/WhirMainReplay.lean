module
public import FormalProof4FHE.HasteBoots.WhirMainExchange

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainReplay
open NativeTranscript InputIndexedOracle
open WhirGoldFour (K)
open WhirMainFold (Edge)
open WhirProofLoop (execute advance challenges post Record Word)
open WhirAlphaReader (scan)
open WhirAlphaPlan (plan width size reads)
open WhirGateLoop (receipt)
open WhirForkExecution (Passed split returned sampled)
open WhirPriorScalars (Ready View back stop)
open WhirPublicRounds (Poly frame Replay values message decode)
open WhirSharedSumcheck (alphaTag State Trace folds)
open WhirRowReplay (stride)
open WhirOodBinding (Root put row BlockTrace)
open WhirAgreement (Cube reduce)
open WhirFoldTransfer (vertices Draws)
open WhirCosetEvaluation (inverses)
open WhirCandidateLedger (Slot)
open WhirSharedMachine (history)
noncomputable section

variable {S R : Type} {q g b k d n : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (c : Edge S R q b k d n g) (round fuel : ℕ) {u : World} {log : List Observation}
    (reader : Input → View c.r → Replay b (d+k)) (src : Root (d+k))

def states (i : Slot) (pre : Input) (v : View c.r) :=
  let a := reader pre v
  put a.current (folds a.past (row a.src i))

theorem replay {h : ℕ} (msg : Fin h → Poly) (out : Record h)
    (f : Cube h → Fin (2^b) → K) (past : List K) (pre : Input) (s : State K)
    (sz0 : s.size = 2^(d+h))
    (ok : Passed u log (execute c.profile round fuel h msg past.length pre s.sigma) out)
    (access : ∀ key : Input, pre <+: key → key <+: post h out pre →
      ∃ v, Ready c.profile key c.plan u v ∧
        reader key v = scan c.profile round src key h pre.length
          (back c.profile (plan c.profile round h past.length pre.length) key.length
            (challenges out)) f past s) :
    (advance h msg out s).size = 2^d ∧
    Draws c.profile c.plan (fun key v => (reader key v).pending) u log h f (challenges out) ∧
    ∀ i, Trace c.profile c.plan (states c reader i) message u log (List.ofFn (challenges out))
      pre (put s (folds past (row src i))) (post h out pre)
      (put (advance h msg out s) (folds (past ++ List.ofFn (challenges out)) (row src i))) := by
  induction h generalizing pre s past with
  | zero =>
    simp only [advance,post,List.ofFn_zero,List.append_nil,Draws,Trace,sz0,and_self,
      forall_const,Nat.add_zero]
  | succ h ih =>
    rw [execute] at ok
    obtain ⟨check,rest⟩ := WhirProofProgram.ensured u ok
    obtain ⟨x,hx,rest⟩ := split rest
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    let key := pre ++ frame round past.length (msg 0)
    have len : key.length = pre.length + width round past.length := by
      unfold key
      rw [List.length_append,size]
    obtain ⟨sz,sub⟩ := receipt (sampled c.profile fuel hx)
    change x.1.length = key.length + stride c.profile alphaTag at sz
    have top := (reads c.profile round fuel tail).1
    simp only [post,Fin.cons_zero,Fin.tail_cons] at access
    obtain ⟨v,hv,eq⟩ := access key (List.prefix_append _ _) (sub.trans top)
    have pos := WhirGateLoop.stride_pos c.profile alphaTag
    rw [scan,ite_eq_right (by rw [← len]; omega)] at eq
    rw [← Nat.add_assoc,pow_succ] at sz0
    have half : (s.next (values (msg 0)) x.2).size = 2^(d+h) := by
      change s.size / 2 = _
      omega
    have run : Passed u log (execute c.profile round fuel h (Fin.tail msg)
          (past ++ [x.2]).length x.1 (s.next (values (msg 0)) x.2).sigma) xs := by
        rw [List.length_append]
        exact tail
    have rest := ih (Fin.tail msg) xs (reduce f x.2) _ _ _ half run
    have step :
        ∀ whole : Input, x.1 <+: whole → whole <+: post h xs x.1 →
          ∃ z, Ready c.profile whole c.plan u z ∧
            reader whole z = scan c.profile round src whole h x.1.length
              (back c.profile (plan c.profile round h (past ++ [x.2]).length x.1.length)
                whole.length (challenges xs)) (reduce f x.2) (past ++ [x.2])
                  (s.next (values (msg 0)) x.2) := by
      intro whole lower upper
      have inc : key <+: whole := sub.trans lower
      obtain ⟨v,hv,eq⟩ := access whole ((List.prefix_append _ _).trans inc) upper
      refine ⟨v,hv,eq.trans ?_⟩
      have le : pre.length + width round past.length + stride c.profile alphaTag ≤ whole.length :=
        by rw [← len,← sz]; exact lower.length_le
      have dec : message (whole.take (pre.length + width round past.length)) = values (msg 0) := by
        rw [← len,← List.prefix_iff_eq_take.mp inc]
        exact decode _ _ _ _
      rw [scan,ite_eq_left le,dec]
      have head : back c.profile (plan c.profile round (h+1) past.length pre.length)
          whole.length (challenges (Fin.cons x xs)) 0 = x.2 := by
        simp only [back,plan,Fin.cons_zero,stop,le,ite_true,challenges]
      rw [head,List.length_append,sz,len]
      simp only [plan,List.length_singleton]
      congr 1
    obtain ⟨last,draws,tr⟩ := rest step
    have he : Fin.tail (challenges (Fin.cons x xs)) = challenges xs := by
      funext i
      simp [Fin.tail,challenges]
    have he' : (fun i : Fin h => challenges (Fin.cons x xs) i.succ) = challenges xs := he
    rw [List.ofFn_succ,he',advance,post]
    simp only [Fin.cons_zero,Fin.tail_cons]
    refine ⟨last,⟨key,x.1,v,hv,congrArg Replay.pending eq,sampled _ _ hx,?_⟩,?_⟩
    · rw [he]
      exact draws
    intro i
    rw [Trace]
    refine ⟨frame round past.length (msg 0),x.1,v,hv,?_,?_,?_,sampled _ _ hx,?_⟩
    · change states c reader i key v = _
      simp only [states,eq]
    · change 2 * (s.size / 2) = s.size
      omega
    · rw [decode]
      exact check
    · rw [decode]
      have r := tr i
      rw [List.append_assoc,List.singleton_append,WhirFinalWeights.joined past [x.2]] at r
      exact r

open WhirTotalView (view ready prefix_view bad)
open WhirMainExchange (Prior)
open WhirBlockAccess (unique)

structure Layout where
  offset : ℕ
  idx : Fin k → Fin c.r
  slots : ∀ i, c.plan (idx i) = plan c.profile round k 0 offset i
  init : Input → View c.r → Word b k × State K

variable (a : Layout c round)

def beginAt (key : Input) (v : View c.r) :=
  a.init (key.take a.offset) (back c.profile c.plan a.offset v)

def read (key : Input) (v : View c.r) : Replay b (d+k) :=
  let start := beginAt c round a key v
  scan c.profile round (c.src start.1) key k a.offset (fun i => v (a.idx i))
    (vertices (inverses c.w k) start.1) [] start.2

def prior (key : Input) (v : View c.r) : Prior b k :=
  ⟨(beginAt c round a key v).1,fun i => v (a.idx i),(read c round a key v).current⟩

variable {msg : Fin k → Poly} {out : Record k} {pre : Input} {s : State K}
    {word : Word b k} {whole : Input}

theorem earlier (ok : Passed u log (execute c.profile round fuel k msg 0 pre s.sigma) out)
    (top : post k out pre <+: whole) (good : u ∉ bad) (len : a.offset = pre.length)
    (init : a.init pre (view c.profile pre c.plan u) = (word,s)) :
    prior c round a whole (view c.profile whole c.plan u) =
      ⟨word,challenges out,advance k msg out s⟩ := by
  have sub := (reads c.profile round fuel ok).1.trans top
  have proj : Ready c.profile whole (plan c.profile round k 0 pre.length) u
      (fun i => view c.profile whole c.plan u (a.idx i)) := by
    intro i
    rw [← len,← a.slots i]
    exact ready _ _ _ _ good _
  have alpha := unique proj (WhirAlphaPlan.ready c.profile round fuel ok top)
  unfold prior read beginAt
  rw [len,← List.prefix_iff_eq_take.mp sub,prefix_view _ _ _ _ sub good,init,alpha]
  exact congrArg (Prior.mk word (challenges out))
    (WhirShiftBytes.completed c.profile round b _ _ _ (vertices (inverses c.w k) word) [] pre s ok top)

theorem block (ok : Passed u (history step q start u).2 (execute c.profile round fuel k msg 0 pre s.sigma) out)
    (good : u ∉ bad) (len : a.offset = pre.length)
    (init : a.init pre (view c.profile pre c.plan u) = (word,s))
    (size : s.size = 2^(d+k)) (hs : c.states = states c reader)
    (hm : c.msg = message) (hr : c.read = fun key v => (reader key v).pending)
    (localRead : ∀ key : Input, pre <+: key → reader key = read c round a key) :
    BlockTrace step start q c.profile c.plan c.states c.msg u (c.src word) (challenges out)
      s (advance k msg out s) ∧
    Draws c.profile c.plan c.read u (history step q start u).2 k
      (vertices (inverses c.w k) word) (challenges out) := by
  have run := replay c round fuel reader (c.src word) msg out
    (vertices (inverses c.w k) word) [] pre s size ok
  rw [hs,hm,hr]
  apply (fun h => And.intro ⟨(run h).1,fun i _ => ⟨pre,post k out pre,(run h).2.2 i⟩⟩ (run h).2.1)
  intro key lower upper
  have hit := ready c.profile key c.plan u good
  have proj : Ready c.profile key (plan c.profile round k 0 pre.length) u
      (fun i => view c.profile key c.plan u (a.idx i)) := by
    intro i
    rw [← len,← a.slots i]
    exact hit _
  have alpha := unique proj (WhirAlphaPlan.earlier c.profile round fuel ok upper)
  refine ⟨_,hit,?_⟩
  rw [localRead key lower]
  unfold read beginAt
  rw [len,← List.prefix_iff_eq_take.mp lower,prefix_view _ _ _ _ lower good,init,alpha]
  rfl


end
end FormalProof4FHE.HasteBoots.WhirMainReplay
