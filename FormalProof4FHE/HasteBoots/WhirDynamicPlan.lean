module
public import FormalProof4FHE.HasteBoots.WhirDynamicAccess
public import FormalProof4FHE.HasteBoots.WhirNonceLocator

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicPlan
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirProofLoop (Word Stage Output Record post challenges execute roundProgram after)
open WhirForkExecution (Check Passed split returned sampled)
open WhirPriorScalars (Request View back)
open WhirOodBinding (Config Edge Root Ticket pointTag coverage)
open WhirFinalPath (Readers Links Setup configure link)
open WhirSharedSumcheck (State alphaTag)
open WhirRowReplay (stride)
open WhirAlphaPlan (width size)
open WhirClassicalRounds (Certificate aux14)
open WhirJointQueries (Log)
open WhirTotalView (view)
open WhirCosetEvaluation (inverses)
open WhirFoldTransfer (vertices Attempt)
open WhirBlockAccess (Layout)
noncomputable section

variable {S R : Type} {q b k d t g : ℕ} (pr : Digest) (round : ℕ)


open WhirNonceLocator (Locator Correct)
open WhirSchedule (Geometry position)
variable {N : ℕ} (z : Locator N)

structure Block (b k : ℕ) where
  r : ℕ
  prior : Fin r → Request
  init : Input → View r → Word b k × State K

abbrev count (N : ℕ) (p : Block b k) := N*(k+1)+p.r

structure Phase (S R : Type) (q b k d N : ℕ) extends Block b k where
  dst : Input → View (count N toBlock) → Root d
  pick : Fin (q+1) → Log (S ⊕ R) → Ticket (count N toBlock) b k

variable (p : Block b k)

def requests : Fin (count N p) → Request :=
  Fin.append (fun j : Fin (N*(k+1)) =>
    let ix : Fin N × Fin (k+1) := finProdFinEquiv.symm j
    let l := z.offset ix.1
    (Fin.cons (⟨pointTag,position pr round k l⟩ : Request) (WhirAlphaPlan.plan pr round k 0 l) : Fin (k+1) → Request) ix.2) p.prior

def slot (i : Fin N) (j : Fin (k+1)) : Fin (count N p) :=
  (finProdFinEquiv (i,j)).castAdd p.r

theorem point (i : Fin N) :
    requests pr round z p (slot p i 0) = ⟨pointTag,position pr round k (z.offset i)⟩ := by
  simp only [requests,slot,Fin.append_left,Equiv.symm_apply_apply,Fin.cons_zero]

theorem slots (i : Fin N) (j : Fin k) :
    requests pr round z p (slot p i j.succ) =
      WhirAlphaPlan.plan pr round k 0 (z.offset i) j := by
  simp only [requests,slot,Fin.append_left,Equiv.symm_apply_apply,Fin.cons_succ]

def initial (xs : Input) (v : View (count N p)) :=
  p.init xs (fun i => v (Fin.natAdd (N*(k+1)) i))

variable (geo : Geometry b k d t g)

def readers : Readers b k d where
  profile := pr
  r := count N p
  plan := requests pr round z p
  read := fun key v =>
    let i := z.locate key
    let l := z.offset i
    let init := initial (N := N) p (key.take l) (back pr (requests pr round z p) l v)
    let src := WhirOodBinding.source geo.cert geo.limit geo.half
      (geo.params.2.1.trans (by decide)) geo.params.1 init.1
    WhirAlphaReader.scan pr round src key k l (fun j => v (slot p i j.succ))
      (vertices (inverses geo.w k) init.1) [] init.2

def config : Config b k d t g :=
  configure (readers pr round z p geo) geo.cert geo.params geo.check geo.limit geo.w geo.half geo.grind

def layout (i : Fin N) : Layout round (config pr round z p geo) :=
  ⟨z.offset i,fun j => slot p i j.succ,slots pr round z p i,initial (N := N) p⟩

variable (ph : Phase S R q b k d N)

def links : Links S R q b k d where
  toReaders := readers pr round z ph.toBlock geo
  dst := ph.dst
  pick := ph.pick
  shift := fun xs v =>
    let i := z.locate xs
    let l := z.offset i
    let plan := requests pr round z ph.toBlock
    let pos := (plan (slot ph.toBlock i 0)).pos
    let init := initial (N := N) ph.toBlock (xs.take l) (back pr plan l v)
    let answers := WhirFoldAnswers.folded geo.w init.1 (fun j => v (slot ph.toBlock i j.succ))
    (ph.dst (xs.take pos) (back pr plan pos v),
      WhirShiftBytes.reconstruct round b t (config pr round z ph.toBlock geo)
        (layout pr round z ph.toBlock geo i) (slot ph.toBlock i 0) xs v answers)

def edge : Edge S R q b k d t g :=
  link q (links pr round z geo ph) geo.cert geo.params geo.check geo.limit geo.w geo.half geo.grind

variable (u : World) (s : State K) (pre : Input) (word : Word b k)

theorem installed (i : Fin N) (len : z.offset i = pre.length)
    (sel : ∀ key : Input, pre <+: key → z.locate key = i)
    (h : p.init pre (view pr pre p.prior u) = (word,s)) :
    WhirDynamicAccess.Local round u (config pr round z p geo)
      (readers pr round z p geo).read s pre word (layout pr round z p geo i) := by
  refine ⟨len,rfl,rfl,rfl,?_,?_⟩
  · have eq : (fun j => view pr pre (requests pr round z p) u (Fin.natAdd (N*(k+1)) j)) =
        view pr pre p.prior u := by
      funext j
      have hs : requests pr round z p (Fin.natAdd (N*(k+1)) j) = p.prior j := by
        simp only [requests,Fin.append_right]
      exact congrArg (fun x => view pr pre (fun _ : Fin 1 => x) u 0) hs
    change initial (N := N) p pre (view pr pre (requests pr round z p) u) = _
    rw [initial,eq,h]
  · intro key sub v
    simp only [readers,sel key sub]
    rfl

theorem terminal {fuel : ℕ} {log : List Observation} {msg : Fin k → WhirPublicRounds.Poly}
    {out : Record k} (good : u ∉ WhirTotalView.bad)
    (ok : Passed u log (execute pr round fuel k msg 0 pre s.sigma) out)
    (loc : Correct z pre) (h : p.init pre (view pr pre p.prior u) = (word,s)) :
    WhirProofLoop.Inputs round (config pr round z p geo) u word msg out pre s := by
  obtain ⟨i,len,sel⟩ := loc
  exact WhirDynamicAccess.inputs round u _ _ s pre word good ok _
    (installed pr round z p geo u s pre word i len sel h)

variable (step : S → OracleMachine.Command S R) (start : S)
    (stage : Stage k) (out : Output k) (target : Root d)

def Inputs :=
  let e := edge pr round z geo ph
  let v := WhirViewMachine.ticketView round u e pre stage out
  let ticket := WhirProofLoop.chosen round q e pre stage out word v
  ph.init pre (view pr pre ph.prior u) = (word,s) ∧
  ph.dst ticket.pre v = target ∧
  coverage step start q ph.dst ph.pick t ticket u

theorem phase {fuel : ℕ} {log : List Observation} {opening : List ℕ → Check Unit}
    (good : u ∉ WhirTotalView.bad)
    (ok : Passed u log (roundProgram round fuel q (edge pr round z geo ph) s pre stage opening) out)
    (loc : Correct z pre)
    (h : Inputs pr round z geo ph u s pre word step start stage out target)
    (response : Fin (2^b) → K)
    (auth : ∀ i, let pos := WhirProofLoop.indexAt b t out.reply.queries.ordered i
      WhirFoldAnswers.folded geo.w word (challenges out.trace) pos = response pos) :
    let e := edge pr round z geo ph
    let v := WhirViewMachine.ticketView round u e pre stage out
    ph.dst (WhirProofRounds.key round stage.msg (after pre out)) v = target ∧
      WhirProofLoop.Prefix round u step start q e s pre stage out word v response ∧
      (links pr round z geo ph).shift out.reply.queries.post.input (WhirViewMachine.queryView u e out) =
        (ph.dst (WhirProofRounds.key round stage.msg (after pre out)) v,
          WhirProofLoop.shift q e s stage out response) := by
  obtain ⟨i,len,sel⟩ := loc
  obtain ⟨init,dst,cover⟩ := h
  refine ⟨dst,WhirDynamicAccess.phase round u s pre word step start (edge pr round z geo ph)
    _ (links pr round z geo ph).shift stage out response good ok _ (slot ph.toBlock i 0)
    (installed pr round z ph.toBlock geo u s pre word i len sel init) ?_ rfl ?_ cover auth⟩
  · obtain ⟨xs,hx,rest⟩ := split ok
    obtain ⟨reply,_,rest⟩ := split rest
    obtain ⟨_,_,ret⟩ := split rest
    obtain rfl := returned ret
    change requests pr round z ph.toBlock (slot ph.toBlock i 0) =
      ⟨pointTag,(WhirProofRounds.key round stage.msg (post k xs pre)).length⟩
    have sz := WhirSchedule.length pr round (fuel := fuel) (msg := stage.checks) (j := 0)
      (sigma := s.sigma) (w := u) (log := log) (pre := pre) (out := xs) hx
    simp only [point,WhirProofRounds.key,List.length_append,TranscriptFrame.encode_length,
      List.length_ofFn,sz,position,len]
  · intro key sub v
    simp only [links,sel key sub]
    rfl

end
end FormalProof4FHE.HasteBoots.WhirDynamicPlan
