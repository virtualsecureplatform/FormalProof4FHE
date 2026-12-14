module
public import FormalProof4FHE.HasteBoots.WhirDynamicSchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCarry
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


open WhirNonceLocator (Locator Correct)
open WhirSharedSumcheck (gammaTag Shift)
open WhirTotalView (bad ready prefix_view)
open WhirDynamicPlan (Block)
open WhirPriorScalars (Ready)

variable {S R : Type} {q b k d t g N B J D T : ℕ}
    (z : Locator N) (a : Links S R q b k d)

def word (B J : ℕ) (root : Root d) : Word B J :=
  if h : root.b = B ∧ root.k = J then
    cast (congrArg₂ Word h.1 h.2) root.word
  else fun _ _ => 0

theorem source (cfg : Config B J D T g) (w : Word B J) :
    word B J (cfg.src w) = w := by
  unfold word
  rw [dite_eq_left (show (cfg.src w).b = B ∧ (cfg.src w).k = J from ⟨rfl,rfl⟩)]
  rfl

def pos (i : Fin N) := z.offset i - stride a.profile gammaTag

def plan : Fin (N+a.r) → Request :=
  Fin.append (fun i => ⟨gammaTag,pos z a i⟩) a.plan

def follow (B J : ℕ) : Block B J where
  r := N+a.r
  prior := plan z a
  init := fun xs v =>
    let i := z.locate xs
    let l := pos z a i
    let prior := back a.profile a.plan l (fun j => v (Fin.natAdd N j))
    let y := a.shift (xs.take l) prior
    (word B J y.1,y.2.next (v (i.castAdd a.r)))

variable {u : World} {log : List Observation} {pre postKey : Input} {x : K}

theorem gamma (good : u ∉ bad)
    (done : WhirGamma.completed a.profile gammaTag pre postKey x (WhirSharedMachine.shared u) log)
    (i : Fin N) (len : pos z a i = pre.length) :
    view a.profile postKey (plan z a) u (i.castAdd a.r) = x := by
  let one : Fin 1 → Request := fun _ => ⟨gammaTag,pre.length⟩
  have real : Ready a.profile postKey one u (fun _ => x) := by
    intro j
    exact WhirGatePlan.from_record _ (WhirGateLoop.record done rfl (List.prefix_refl _))
  have same := WhirBlockAccess.unique (ready a.profile postKey one u good) real
  have slot : plan z a (i.castAdd a.r) = one 0 := by
    simp only [plan,Fin.append_left,len,one]
  exact (congrArg (fun r => view a.profile postKey (fun _ : Fin 1 => r) u 0) slot).trans
    (congrFun same 0)

theorem init (good : u ∉ bad) (loc : Correct z postKey)
    (done : WhirGamma.completed a.profile gammaTag pre postKey x (WhirSharedMachine.shared u) log)
    {root : Root d} {shift : Shift}
    (read : a.shift pre (view a.profile pre a.plan u) = (root,shift)) (B J : ℕ) :
    (follow z a B J).init postKey (view a.profile postKey (plan z a) u) =
      (word B J root,shift.next x) := by
  obtain ⟨i,len,sel⟩ := loc
  obtain ⟨size,sub⟩ := WhirGateLoop.receipt done
  have idx := sel postKey (List.prefix_refl _)
  have eq : pos z a i = pre.length := by rw [pos,len,size,Nat.add_sub_cancel]
  have proj : (fun j => view a.profile postKey (plan z a) u (Fin.natAdd N j)) =
      view a.profile postKey a.plan u := by
    funext j
    have slot : plan z a (Fin.natAdd N j) = a.plan j := by simp only [plan,Fin.append_right]
    exact congrArg (fun r => view a.profile postKey (fun _ : Fin 1 => r) u 0) slot
  simp only [follow,idx,eq,proj,← List.prefix_iff_eq_take.mp sub,
    prefix_view _ _ _ _ sub good,read,gamma z a good done i eq]

theorem draw {round fuel : ℕ} {edge : Edge S R q b k d t g} {s : State K}
    {stage : Stage k} {out : Output k} {opening : List ℕ → Check Unit}
    (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) out) :
    WhirGamma.completed edge.profile gammaTag out.reply.queries.post.input out.reply.post
      out.reply.gamma (WhirSharedMachine.shared u) log := by
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨_,ex,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨_,_,rest⟩ := split ex
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,hg,ret⟩ := split rest
  obtain rfl := returned ret
  exact sampled edge.profile fuel hg

def Started (pr : Digest) (p : Block B J) (key : Input) (w : Word B J) (s : State K)
    (world : World) :=
  p.init key (view pr key p.prior world) = (w,s)

theorem transfer (link : Links S R q b k (D+J)) {p : Block B J} (eq : p = follow z link B J)
    (good : u ∉ bad) (loc : Correct z postKey)
    (done : WhirGamma.completed link.profile gammaTag pre postKey x (WhirSharedMachine.shared u) log)
    {rootX : Root (D+J)} {shift : Shift} {cfg : Config B J D T g} {w : Word B J}
    (dst : rootX = cfg.src w)
    (read : link.shift pre (view link.profile pre link.plan u) = (rootX,shift)) :
    Started link.profile p postKey w (shift.next x) u := by
  subst p
  rw [dst] at read
  exact (init z link good loc done read B J).trans (by rw [source])

end
end FormalProof4FHE.HasteBoots.WhirCarry
