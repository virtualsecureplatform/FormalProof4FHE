module
public import FormalProof4FHE.HasteBoots.WhirCausalBack

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalAlpha
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofLoop (Word Record Replayed challenges execute post)
open WhirPublicRounds (Poly Replay message frame values)
open WhirForkExecution (Passed split returned sampled)
open WhirSharedSumcheck (State alphaTag folds)
open WhirKeyCache (Decoded decode Selectors Stable)
open WhirCandidateLedger (Slot)
open WhirPriorScalars (Ready rate Request View back)
open WhirCausalBack (Alphas Clean)
open WhirOodBinding (Config Root row put)
open WhirSharedMachine (history shared)
open WhirNonceLocator (Locator Correct)
open WhirTotalView (view ready)
open WhirDynamicPlan (Block readers config installed layout)
open WhirRowSearch (streamKey)
open WhirAgreement (Cube)
open WhirAuxLinear (trap)
open WhirMerkleCache (cache)
open scoped Classical
noncomputable section

variable {S R : Type} {b k d t g N r fuel h : ℕ} (pr ctx : Digest) (sel : Selectors)
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

structure Start (b k : ℕ) where
  n : ℕ
  prior : Fin n → Request
  get : Decoded → Input → View n → Word b k × State K

variable (round : ℕ) (loc : Locator N) (p : Start b k) (cfg : Config b k d t g)

def Start.atKey (p : Start b k) (a : Decoded) : Block b k := ⟨p.n,p.prior,p.get a⟩

def geometry : WhirSchedule.Geometry b k d t g :=
  ⟨cfg.agr,cfg.cert,cfg.params,cfg.check,cfg.limit,cfg.w,cfg.half,cfg.grind⟩

def Fits (p : Start b k) (u : World) (pre : Input) (word : Word b k) (s : State K) :=
  ∀ x : Input, pre <+: x →
    p.get (decode pr ctx sel x (cache step start q u)) pre (view pr pre p.prior u) = (word,s)

def scan (xs : Input) (a : Decoded) :=
  (readers pr round loc (p.atKey a) (geometry cfg)).read xs

def localScan (u : World) (xs : Input) :=
  scan pr round loc p cfg xs (decode pr ctx sel (streamKey pr alphaTag xs) (cache step start q u))

variable {u : World} {log : List Observation} {s : State K} {pre : Input}
    {word : Word b k} {msg : Fin k → Poly} {out : Record k}

theorem replay (good : u ∉ WhirTotalView.bad)
    (ok : Passed u log (execute pr round fuel k msg 0 pre s.sigma) out)
    (pos : Correct loc pre) (fits : Fits pr ctx sel step start q p u pre word s) :
    let a := decode pr ctx sel pre (cache step start q u)
    let c := config pr round loc (p.atKey a) (geometry cfg)
    Replayed round c (localScan pr ctx sel step start q round loc p cfg u) u (cfg.src word)
      k msg out (WhirFoldTransfer.vertices (WhirCosetEvaluation.inverses cfg.w k) word) [] pre s := by
  intro a c
  obtain ⟨i,len,choose⟩ := pos
  apply WhirAlphaReader.replay round c fuel _ _ _ _ _ _ _ _ ok
  intro key lower upper
  let x := streamKey pr alphaTag key
  let v := decode pr ctx sel x (cache step start q u)
  let block := p.atKey v
  let cc := config pr round loc block (geometry cfg)
  let l := layout pr round loc block (geometry cfg) i
  have localOk := installed pr round loc block (geometry cfg) u s pre word i len choose
    (fits x (WhirCausalMachine.subkey pr lower))
  have init : l.init pre (view pr pre cc.plan u) = (word,s) := localOk.2.2.2.2.1
  let w := view pr key cc.plan u
  have hit : Ready pr key cc.plan u w := ready _ _ _ _ good
  have proj : Ready pr key (WhirAlphaPlan.plan pr round k 0 pre.length) u
      (fun j => w (l.idx j)) := by
    intro j
    have sz : l.offset = pre.length := len
    have slot : cc.plan (l.idx j) = WhirAlphaPlan.plan pr round k 0 l.offset j := l.slots j
    rw [← sz,← slot]
    exact hit _
  have alpha := WhirBlockAccess.unique proj (WhirAlphaPlan.earlier pr round fuel ok upper)
  refine ⟨w,hit,?_⟩
  refine (localOk.2.2.2.2.2 key lower w).trans ?_
  change WhirBlockAccess.read round cc l key w = _
  unfold WhirBlockAccess.read
  have small : back pr cc.plan pre.length w = view pr pre cc.plan u :=
    WhirTotalView.prefix_view _ _ _ _ lower good
  have sz : l.offset = pre.length := len
  change back cc.profile cc.plan pre.length w = _ at small
  rw [sz,← List.prefix_iff_eq_take.mp lower,small,init,alpha]
  rfl

def gap (i : Slot) (xs : Input) (a : Replay b r) :=
  (put a.current (folds a.past (row a.src i))).gap (message xs)

theorem clean {c : Config b k d t g} {read : Input → View c.r → Replay b (d+k)}
    {src : Root (d+k)} (i : Slot)
    (safe : ∀ key last z, WhirGamma.completed c.profile alphaTag key last z (shared u) log →
      ∀ v, Ready c.profile key c.plan u v → ¬ trap (gap i key (read key v)) z)
    {m : Fin h → Poly} {o : Record h} {f : Cube h → Fin (2^b) → K} {past : List K}
    (ok : Passed u log (execute c.profile round fuel h m past.length pre s.sigma) o)
    (seen : Replayed round c read u src h m o f past pre s) :
    Clean h m o (put s (folds past (row src i))) := by
  induction h generalizing pre s past with
  | zero => trivial
  | succ h ih =>
    rw [execute] at ok
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured u ok).2
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    rw [Replayed] at seen
    rw [Clean]
    simp only [Fin.cons_zero,Fin.tail_cons] at seen ⊢
    obtain ⟨⟨v,readyV,eq⟩,more⟩ := seen
    constructor
    · have no := safe _ _ _ (sampled c.profile fuel hx) v readyV
      rw [eq,gap,WhirPublicRounds.decode] at no
      exact no
    · have run : Passed u log (execute c.profile round fuel h (Fin.tail m)
          (past ++ [x.2]).length x.1 (s.next (values (m 0)) x.2).sigma) xs := by
        rw [List.length_append]
        exact tail
      have result := ih run more
      rw [WhirFinalWeights.joined] at result
      exact result

def plan : Fin (N*(k+1)+p.n) → Request :=
  WhirDynamicPlan.requests pr round loc (⟨p.n,p.prior,fun _ _ => (0,⟨0,0,0,0⟩)⟩ : Block b k)

theorem charge :
    ∃ e : Set World, law e ≤ (2^36 : ENNReal) * rate q 2 ∧
      ∀ w ∉ e, Stable step start q pr ctx sel w → w ∉ WhirTotalView.bad →
      ∀ {fuel msg pre s out word}, Passed w (history step q start w).2
        (execute pr round fuel k msg 0 pre (State.sigma s)) out →
        Correct loc pre → Fits pr ctx sel step start q p w pre word s →
        Alphas (cfg.src word) msg out s := by
  let fail := fun i xs a v => trap (gap i xs (scan pr round loc p cfg xs a v))
  obtain ⟨e,sz,he⟩ := WhirOodBinding.slots _ (rate q 2) (fun i =>
    WhirKeyCache.charge step start q pr ctx sel alphaTag (plan pr round loc p)
      (fail i) 2 (fun _ _ _ => WhirAuxLinear.count _))
  refine ⟨e,sz,?_⟩
  intro w out stable good fuel msg pre s trace word ok pos fits i _
  let a := decode pr ctx sel pre (cache step start q w)
  let c := config pr round loc (p.atKey a) (geometry cfg)
  have seen := replay pr ctx sel step start q round loc p cfg good ok pos fits
  exact clean round (c := c) (read := localScan pr ctx sel step start q round loc p cfg w)
    (past := []) (fuel := fuel) (s := s) i (he w out i stable) ok seen

end
end FormalProof4FHE.HasteBoots.WhirCausalAlpha
