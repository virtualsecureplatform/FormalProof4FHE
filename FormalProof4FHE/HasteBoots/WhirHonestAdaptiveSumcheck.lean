module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarScope
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar
public import FormalProof4FHE.HasteBoots.WhirCausalSafety

@[expose] public section
/-! Sumcheck after arbitrary preparation that leaves the scalar challenge keys fresh. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSumcheck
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
open WhirCausalAlpha (gap Start Fits plan localScan geometry scan)
open WhirCausalGamma (failure read small before reconstruct)
open WhirProofLoop (roundProgram)
open WhirCausalBack (Gammas)
open WhirSharedSumcheck (gammaTag)
open WhirOodBinding (Edge)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
open OracleProgram (Program)
open OracleProgramMachine (step)
open WhirHonestScalarScope (Fresh scalarFresh)
open scoped Classical
noncomputable section

variable {X A : Type} {b k d t g N r fuel h : ℕ}

theorem extend {x y : Input} (head : x.head? = some 0) (sub : x <+: y) :
    y.head? = some 0 := by
  obtain ⟨z,rfl⟩ := sub
  cases x with
  | nil => cases head
  | cons => exact head

section
variable (round : ℕ) {u : World} {log : List Observation} {s : State K} {pre : Input}

private theorem clean {c : Config b k d t g} {read : Input → View c.r → Replay b (d+k)}
    {src : Root (d+k)} (i : Slot)
    (safe : ∀ key last z, key.head? = some 0 → WhirGamma.completed c.profile alphaTag key last z (shared u) log →
      ∀ v, Ready c.profile key c.plan u v → ¬ trap (gap i key (read key v)) z)
    {m : Fin h → Poly} {o : Record h} {f : Cube h → Fin (2^b) → K} {past : List K}
    (head : pre.head? = some 0)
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
    have key := extend head (List.prefix_append _ (frame round past.length (m 0)))
    have done := sampled c.profile fuel hx
    constructor
    · have no := safe _ _ _ key done v readyV
      rw [eq,gap,WhirPublicRounds.decode] at no
      exact no
    · have run : Passed u log (execute c.profile round fuel h (Fin.tail m)
          (past ++ [x.2]).length x.1 (s.next (values (m 0)) x.2).sigma) xs := by
        rw [List.length_append]
        exact tail
      have result := ih (extend key (WhirGateLoop.receipt done).2) run more
      rw [WhirFinalWeights.joined] at result
      exact result

end

variable (prep : Program X) (joint : Program A) (branch : X → Program A) (q : ℕ)
    (pr ctx : Digest) (sel : X → Selectors) (round : ℕ)
    (loc : X → Locator N) (p : X → Start b k)

def Agrees (w : World) :=
  (path prep w).length ≤ q ∧ path (branch (answer prep w)) w = path joint w ∧
  Stable step (branch (answer prep w)) q pr ctx (sel (answer prep w)) w ∧
  w ∉ WhirTotalView.bad

theorem alpha (cfg : X → Config b k d t g) (guarded : Fresh prep pr) :
    ∃ e : Set World, law e ≤ (2^36 : ENNReal) * rate q 2 ∧
      ∀ w ∉ e, Agrees prep joint branch q pr ctx sel w →
      let x := answer prep w
      ∀ {fuel msg pre s out word}, Passed w (history step q (branch x) w).2
        (execute pr round fuel k msg 0 pre (State.sigma s)) out →
        pre.head? = some 0 → Correct (loc x) pre →
        Fits pr ctx (sel x) step (branch x) q (p x) w pre word s →
        Alphas ((cfg x).src word) msg out s := by
  let fail := fun i x xs a v => trap (gap i xs (scan pr round (loc x) (p x) (cfg x) xs a v))
  obtain ⟨e,sz,he⟩ := WhirOodBinding.slots _ (rate q 2) (fun i =>
    WhirHonestAdaptiveScalar.decoded prep q pr alphaTag (fun x => N*(k+1)+(p x).n)
      (fun x => plan pr round (loc x) (p x)) joint branch ctx sel
      (fail i) 2 (fun _ _ _ _ => WhirAuxLinear.count _))
  refine ⟨e,sz,?_⟩
  intro w out agree x fuel msg pre s trace word ok head pos fits i _
  obtain ⟨le,eq,stable,good⟩ := agree
  let a := decode pr ctx (sel x) pre (cache step (branch x) q w)
  let c := config pr round (loc x) ((p x).atKey a) (geometry (cfg x))
  have seen := WhirCausalAlpha.replay pr ctx (sel x) step (branch x) q round (loc x) (p x)
    (cfg x) good ok pos fits
  exact clean round (c := c)
    (read := localScan pr ctx (sel x) step (branch x) q round (loc x) (p x) (cfg x) w)
    (past := []) (fuel := fuel) (s := s) i (fun key last z h =>
      he w out i le eq stable key last z (scalarFresh guarded w _ key h (.inl rfl)))
    head ok seen

theorem gamma {S R : Type} (edge : X → Edge S R q b k d t g)
    (profile : ∀ x, (edge x).profile = pr) (nextRoot : X → Decoded → Root d)
    (limit : t+1 ≤ 107) (guarded : Fresh prep pr) :
    ∃ e : Set World, law e ≤ (2^36 : ENNReal) * rate q 107 ∧
      ∀ w ∉ e, Agrees prep joint branch q pr ctx sel w →
      let x := answer prep w
      ∀ {fuel s pre stage opening out word response dst},
        Passed w (history step q (branch x) w).2 (roundProgram round fuel q (edge x) s pre stage opening) out →
        pre.head? = some 0 → Correct (loc x) pre →
        Fits pr ctx (sel x) step (branch x) q (p x) w pre word s →
        WhirCausalPull.Matches (edge x).w out word response →
        (∀ y : Input, out.reply.queries.post.input <+: y →
          nextRoot x (decode pr ctx (sel x) y (cache step (branch x) q w)) = dst) →
        Gammas (edge x).toConfig dst stage out response s := by
  let fail := fun i x xs a v => failure i (nextRoot x a)
    (read pr round (loc x) (p x) (edge x).toConfig xs a v)
  obtain ⟨e,sz,he⟩ := WhirOodBinding.slots _ (rate q 107) (fun i =>
    WhirHonestAdaptiveScalar.decoded prep q pr gammaTag (fun x => N*(k+1)+(p x).n)
      (fun x => plan pr round (loc x) (p x)) joint branch ctx sel
      (fail i) 107 (fun _ _ _ _ => small ..))
  refine ⟨e,sz,?_⟩
  intro w outside agree x fuel s pre stage opening out word response dst
    ok head pos fits auth found i _ bad
  obtain ⟨le,logs,stable,good⟩ := agree
  let key := out.reply.queries.post.input
  let y := streamKey pr gammaTag key
  have sub : key <+: y := by
    unfold y
    rw [WhirAuxFork.prefix_key]
    exact List.prefix_append _ _
  have prior := before round (edge x) ok
  have completed := WhirCarry.draw ok
  rw [profile x] at completed
  have no := he w outside i le logs stable key _ _
    (scalarFresh guarded w _ key (extend head prior) (.inr rfl)) completed _
    (ready pr key (plan pr round (loc x) (p x)) w good)
  have init := fits y (prior.trans sub)
  have eq := reconstruct round (loc x) (p x) (edge x) good ok pos
    (decode pr ctx (sel x) y (cache step (branch x) q w)) (by rw [profile x]; exact init) auth
  dsimp only at eq
  rw [profile x] at eq
  unfold fail at no
  rw [found y sub,eq] at no
  exact no ⟨limit,bad⟩

open WhirProofLoop (after shift)
open WhirCausalGamma (carry)

theorem phase {D T M B J : ℕ} (edge : X → Edge (Program A) A q b k (D+J) t g)
    (profile : ∀ x, (edge x).profile = pr) (nextLoc : X → Locator M)
    (cfg : X → Config B J D T g) (nextWord : Decoded → Word B J)
    (limit : t+1 ≤ 107) (guarded : Fresh prep pr) :
    ∃ e : Set World, law e ≤ WhirCausalSafety.price q ∧
      ∀ w ∉ e, Agrees prep joint branch q pr ctx sel w →
      let x := answer prep w
      ∀ {fuel s pre st opening out word response dst},
        Passed w (history step q (branch x) w).2 (roundProgram round fuel q (edge x) s pre st opening) out →
        pre.head? = some 0 → Correct (loc x) pre → Correct (nextLoc x) out.reply.post →
        Fits pr ctx (sel x) step (branch x) q (p x) w pre word s →
        WhirCausalPull.Matches (edge x).w out word response →
        (∀ y : Input, WhirProofRounds.key round st.msg (after pre out) <+: y →
          nextWord (decode pr ctx (sel x) y (cache step (branch x) q w)) = dst) →
        Alphas ((edge x).src word) st.checks out.trace s ∧
        Gammas (edge x).toConfig ((cfg x).src dst) st out response s ∧
        out.reply.post.head? = some 0 ∧
        Fits pr ctx (sel x) step (branch x) q
          (carry pr round (loc x) (p x) (nextLoc x) (edge x).toConfig nextWord)
          w out.reply.post dst ((shift q (edge x) s st out response).next out.reply.gamma) := by
  obtain ⟨e0,b0,h0⟩ := alpha prep joint branch q pr ctx sel round loc p
    (fun x => (edge x).toConfig) guarded
  obtain ⟨e1,b1,h1⟩ := gamma prep joint branch q pr ctx sel round loc p edge profile
    (fun x a => (cfg x).src (nextWord a)) limit guarded
  refine ⟨e0 ∪ e1,(measure_union_le _ _).trans (add_le_add b0 b1),?_⟩
  intro w outside agree x fuel s pre st opening out word response dst ok head pos pos' fits auth found
  have link := WhirCausalSafety.point round (edge x) ok
  have read := fun y (sub : out.reply.queries.post.input <+: y) => found y (link.trans sub)
  have msgs := (WhirCausalMachine.messages ok).1
  rw [profile x] at msgs
  refine ⟨h0 w (fun h => outside (.inl h)) agree msgs head pos fits,
    h1 w (fun h => outside (.inr h)) agree ok head pos fits auth
      (fun y sub => congrArg (cfg x).src (read y sub)),
    extend head ((before round (edge x) ok).trans (WhirGateLoop.receipt (WhirCarry.draw ok)).2),?_⟩
  have advance := WhirCausalGamma.advance ctx (sel x) step (branch x) round (loc x) (p x)
    (edge x) (nextLoc x) nextWord agree.2.2.2 ok pos pos' (word := word) (dst := dst)
    (by rw [profile x]; exact fits) auth (by rw [profile x]; exact read)
  rw [profile x] at advance
  exact advance

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSumcheck
