module
public import FormalProof4FHE.HasteBoots.WhirAlphaPlan

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAlphaReader
open NativeRootMessage (Digest)
open NativeTranscript InputIndexedOracle
open WhirProofLoop (execute post Record challenges Replayed Inputs Word)
open WhirGateLoop (receipt)
open WhirForkExecution (Passed split returned sampled)
open WhirPriorScalars (Ready View back stop)
open WhirPublicRounds (Poly frame Replay values message decode states)
open WhirSharedSumcheck (alphaTag State)
open WhirRowReplay (stride)
open WhirGoldFour (K)
open WhirAlphaPlan (plan width size reads earlier)
open WhirOodBinding (Config Root)
open WhirAgreement (Cube reduce)
open WhirFoldTransfer (vertices)
open WhirCosetEvaluation (inverses)
noncomputable section

variable {b n k d t g : ℕ} (pr : Digest) (round : ℕ)

/-- Decode completed polynomial frames and fold the pending word up to the current request. -/
def scan (src : Root n) (key : Input) :
    (h : ℕ) → ℕ → View h → (Cube h → Fin (2^b) → K) → List K → State K → Replay b n
  | 0, _, _, _, past, s => ⟨src,past,s,⟨0,fun _ _ => 0⟩⟩
  | h+1, l, v, f, past, s =>
    let pos := l + width round past.length
    let next := pos + stride pr alphaTag
    if next ≤ key.length then
      scan src key h next (Fin.tail v) (reduce f (v 0)) (past ++ [v 0])
        (s.next (message (key.take pos)) (v 0))
    else ⟨src,past,s,⟨h,f⟩⟩

variable (cfg : Config b k d t g) (fuel : ℕ) {u : World} {log : List Observation}
    (reader : Input → View cfg.r → Replay b (d+k)) (src : Root (d+k))

theorem replay {h : ℕ} (msg : Fin h → Poly) (out : Record h)
    (f : Cube h → Fin (2^b) → K) (past : List K) (pre : Input) (s : State K)
    (ok : Passed u log (execute cfg.profile round fuel h msg past.length pre s.sigma) out)
    (access : ∀ key : Input, pre <+: key → key <+: post h out pre →
      ∃ v, Ready cfg.profile key cfg.plan u v ∧
        reader key v = scan cfg.profile round src key h pre.length
          (back cfg.profile (plan cfg.profile round h past.length pre.length) key.length
            (challenges out)) f past s) :
    Replayed round cfg reader u src h msg out f past pre s := by
  induction h generalizing pre s past with
  | zero => trivial
  | succ h ih =>
    rw [execute] at ok
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured u ok).2
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    let key := pre ++ frame round past.length (msg 0)
    have len : key.length = pre.length + width round past.length := by
      unfold key
      rw [List.length_append,size]
    obtain ⟨sz,sub⟩ := receipt (sampled cfg.profile fuel hx)
    change x.1.length = key.length + stride cfg.profile alphaTag at sz
    have top := (reads cfg.profile round fuel tail).1
    simp only [post,Fin.cons_zero,Fin.tail_cons] at access
    rw [Replayed]
    simp only [Fin.cons_zero,Fin.tail_cons]
    constructor
    · obtain ⟨v,hv,eq⟩ := access key (List.prefix_append _ _) (sub.trans top)
      refine ⟨v,hv,eq.trans ?_⟩
      have pos := WhirGateLoop.stride_pos cfg.profile alphaTag
      rw [scan,ite_eq_right (by rw [← len]; omega)]
    · have run : Passed u log (execute cfg.profile round fuel h (Fin.tail msg)
          (past ++ [x.2]).length x.1 (s.next (values (msg 0)) x.2).sigma) xs := by
        rw [List.length_append]
        exact tail
      apply ih _ _ _ _ _ _ run
      intro whole lower upper
      have inc : key <+: whole := sub.trans lower
      obtain ⟨v,hv,eq⟩ := access whole ((List.prefix_append _ _).trans inc) upper
      refine ⟨v,hv,eq.trans ?_⟩
      have le : pre.length + width round past.length + stride cfg.profile alphaTag ≤ whole.length :=
        by rw [← len,← sz]; exact lower.length_le
      have dec : message (whole.take (pre.length + width round past.length)) = values (msg 0) := by
        rw [← len,← List.prefix_iff_eq_take.mp inc]
        exact decode _ _ _ _
      rw [scan,ite_eq_left le,dec]
      have head : back cfg.profile (plan cfg.profile round (h+1) past.length pre.length)
          whole.length (challenges (Fin.cons x xs)) 0 = x.2 := by
        simp only [back,plan,Fin.cons_zero,stop,le,ite_true,challenges]
      rw [head,List.length_append,sz,len]
      simp only [plan,List.length_singleton]
      congr 1

open WhirPriorScalars (Request)
open WhirOodBinding (put row)
open WhirSharedSumcheck (folds)

theorem extend {r : ℕ} {old : Fin r → Request} {pre key : Input} {v : View r}
    (done : ∀ i, stop pr (old i) ≤ pre.length)
    (hit : Ready pr pre old u v) (sub : pre <+: key) : Ready pr key old u v := by
  intro i
  have p := hit i
  rw [ite_eq_left (done i)] at p
  rw [ite_eq_left ((done i).trans sub.length_le)]
  have len : (old i).pos ≤ pre.length := by
    have h := done i
    unfold stop at h
    omega
  have eq : pre.take (old i).pos = key.take (old i).pos := by
    conv => lhs; rw [List.prefix_iff_eq_take.mp sub,List.take_take,min_eq_left len]
  rw [← eq]
  exact p

theorem joined {r l : ℕ} {old : Fin r → Request} {fresh : Fin l → Request}
    {key : Input} {v : View r} {z : View l}
    (a : Ready pr key old u v) (b : Ready pr key fresh u z) :
    Ready pr key (Fin.append old fresh) u (Fin.append v z) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact a j
  · simp only [Fin.append_right]
    exact b j

variable (l : ℕ) (init : Input → View cfg.r → Word b k × State K)

def read (key : Input) (v : View (cfg.r + k)) : Replay b (d+k) :=
  let start := init (key.take l) (fun i => v (Fin.castAdd k i))
  scan cfg.profile round (cfg.src start.1) key k l (fun i => v (Fin.natAdd cfg.r i))
    (vertices (inverses cfg.w k) start.1) [] start.2

/-- Retain the prior requests and append the block's alpha plan. -/
def install : Config b k d t g :=
  { cfg with
    r := cfg.r + k
    plan := Fin.append cfg.plan (plan cfg.profile round k 0 l)
    read := fun key v => (read round cfg l init key v).pending
    states := fun i key v =>
      let a := read round cfg l init key v
      put a.current (folds a.past (row a.src i))
    msg := message }

variable {msg : Fin k → Poly} {out : Record k} {pre : Input} {s : State K}
    {word : Word b k} {v : View cfg.r}

theorem inputs (len : pre.length = l)
    (done : ∀ i, stop cfg.profile (cfg.plan i) ≤ l)
    (prior : Ready cfg.profile pre cfg.plan u v) (start : init pre v = (word,s))
    (ok : Passed u log (execute cfg.profile round fuel k msg 0 pre s.sigma) out) :
    Inputs round (install round cfg l init) u word msg out pre s := by
  subst l
  let c := install round cfg pre.length init
  refine ⟨read round cfg pre.length init,rfl,rfl,rfl,?_⟩
  apply replay round c fuel (read round cfg pre.length init) (cfg.src word) msg out
    (vertices (inverses cfg.w k) word) [] pre s ok
  intro key sub top
  let z := back cfg.profile (plan cfg.profile round k 0 pre.length) key.length (challenges out)
  have ready := joined cfg.profile (extend cfg.profile done prior sub)
    (earlier cfg.profile round fuel ok top)
  refine ⟨Fin.append v z,ready,?_⟩
  unfold read
  simp only [Fin.append_left,Fin.append_right,← List.prefix_iff_eq_take.mp sub,start]
  rfl

theorem block (len : pre.length = l)
    (done : ∀ i, stop cfg.profile (cfg.plan i) ≤ l)
    (prior : Ready cfg.profile pre cfg.plan u v) (start : init pre v = (word,s))
    (ok : Passed u log (execute cfg.profile round fuel k msg 0 pre s.sigma) out) :
    WhirPublicRounds.Block (install round cfg l init) u log round word (challenges out)
      s (WhirProofLoop.advance k msg out s) :=
  WhirProofLoop.block_ok round fuel _ _ _ ok (inputs round cfg fuel l init len done prior start ok)
end
end FormalProof4FHE.HasteBoots.WhirAlphaReader
