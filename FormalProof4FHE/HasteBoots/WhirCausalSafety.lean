module
public import FormalProof4FHE.HasteBoots.WhirCausalGamma

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalSafety
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofLoop (Word Stage Output roundProgram challenges shift post indexAt after)
open WhirForkExecution (Passed Check split returned)
open WhirSharedSumcheck (State)
open WhirKeyCache (Decoded decode Selectors Stable)
open WhirPriorScalars (rate back)
open WhirCausalBack (Alphas Gammas Safe Initial)
open WhirCausalAlpha (Start Fits)
open WhirCausalGamma (carry)
open WhirOodBinding (Config Edge)
open WhirSharedMachine (history)
open WhirNonceLocator (Locator Correct constant)
open WhirTotalView (view)
open WhirMerkleCache (cache)
open WhirRepresentative (Geometry Reached final step)
open WhirTrialCoverage (aux base w1 w2 w3)
open WhirForkVerifier (Wire stage inst)
open WhirAuxFork (Parent)
open WhirForkPath (Public)
open WhirContinuation (Trace)
open WhirCausalTrace (prog selectors)
open WhirInitialReplay (schedule requests offset prior)
open WhirDynamicSchedule (loc1 loc2 loc3)
open WhirNonceOffsets (initial)
noncomputable section

variable {S R : Type} {b k d t g N M B J D T q n m : ℕ} (pr ctx : Digest) (sel : Selectors)
    (run : S → OracleMachine.Command S R) (start : S)
    (round : ℕ) (loc : Locator N) (p : Start b k)
    (edge : Edge S R q b k (D+J) t g) (nextLoc : Locator M)
    (cfg : Config B J D T g) (nextWord : Decoded → Word B J)

def price (q : ℕ) := (2^36 : ENNReal) * rate q 2 + 2^36 * rate q 107

theorem point {u : World} {log : List Observation} {s : State K} {pre : Input}
    {fuel : ℕ} {st : Stage k} {o : Output k} {opening : List ℕ → Check Unit}
    (ok : Passed u log (roundProgram round fuel q edge s pre st opening) o) :
    WhirProofRounds.key round st.msg (after pre o) <+: o.reply.queries.post.input := by
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨_,ex,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  exact WhirBlockAccess.point_prefix round fuel ex

theorem phase (limit : t+1 ≤ 107) :
    ∃ e : Set World, law e ≤ price q ∧
      ∀ w ∉ e, Stable run start q edge.profile ctx sel w → w ∉ WhirTotalView.bad →
      ∀ {fuel s pre st opening out word response dst},
        Passed w (history run q start w).2 (roundProgram round fuel q edge s pre st opening) out →
        Correct loc pre → Correct nextLoc out.reply.post →
        Fits edge.profile ctx sel run start q p w pre word s →
        WhirCausalPull.Matches edge.w out word response →
        (∀ x : Input, WhirProofRounds.key round st.msg (after pre out) <+: x →
          nextWord (decode edge.profile ctx sel x (cache run start q w)) = dst) →
        Alphas (edge.src word) st.checks out.trace s ∧
        Gammas edge.toConfig (cfg.src dst) st out response s ∧
        Fits edge.profile ctx sel run start q
          (carry edge.profile round loc p nextLoc edge.toConfig nextWord)
          w out.reply.post dst ((shift q edge s st out response).next out.reply.gamma) := by
  obtain ⟨e0,b0,h0⟩ := WhirCausalAlpha.charge edge.profile ctx sel run start q round loc p edge.toConfig
  obtain ⟨e1,b1,h1⟩ := WhirCausalGamma.charge ctx sel run start round loc p edge
    (fun a => cfg.src (nextWord a)) limit
  refine ⟨e0 ∪ e1,(measure_union_le _ _).trans (add_le_add b0 b1),?_⟩
  intro w outside stable good fuel s pre st opening out word response dst ok pos pos' fits auth found
  have link := point round edge ok
  have read := fun x (sub : out.reply.queries.post.input <+: x) => found x (link.trans sub)
  exact ⟨h0 w (fun h => outside (.inl h)) stable good (WhirCausalMachine.messages ok).1 pos fits,
    h1 w (fun h => outside (.inr h)) stable good ok pos fits auth
      (fun x sub => congrArg cfg.src (read x sub)),
    WhirCausalGamma.advance ctx sel run start round loc p edge nextLoc nextWord
      good ok pos pos' fits auth read⟩

variable [NeZero k] (pub : Public n m k) (z : Geometry g)
    (q fuel : ℕ) (init : Check (Parent × Wire k))

def first : Start 15 2 :=
  ⟨_,requests pr pub,fun a xs v =>
    let key := xs.take (offset pr pub)
    let r := WhirStageReplay.restore pr (schedule pr pub a.parent) key
      (back pr (prior pr pub) (offset pr pub) (Fin.tail v))
    (a.base (v 0),WhirFirstReader.state r.1 r.2 (v 0) (WhirAuxMask.readClaim key))⟩

theorem beginAt {u : World} {a : Parent} {wire : Wire k} {o : WhirForkVerifier.Output k} {r : Trace}
    (hit : Reached z pr pub q fuel init u a wire o r)
    (clean : ¬ WhirMultiProof.Collision (final z pr pub q fuel init u)) (good : u ∉ WhirTotalView.bad) :
    let data := stage pub a wire o.batch o.lin o.fold
    let i := inst pub a wire data o.beta
    Fits pr pub.ctx (selectors pr pub) (step k) (prog pr pub z q fuel init) q (first pr pub)
      u o.post (base pub (final z pr pub q fuel init u) a wire o)
      (WhirSharedPath.initialState i data o.beta o.eta) := by
  intro data i x sub
  obtain ⟨mid,_⟩ := WhirCausalTrace.parts pr pub z q fuel init hit
  have len := WhirNonceOffsets.start pr pub (step k) (prog pr pub z q fuel init) q mid
  obtain ⟨h⟩ := WhirForkVerifier.replay pr pub a wire (step k) (prog pr pub z q fuel init) q mid
  have last := h.path.fourth
  rw [h.key,h.eta,h.post] at last
  obtain ⟨parent,word⟩ := (WhirCausalTrace.correct pr pub z q fuel init hit clean x).1
    ((WhirGateLoop.receipt last).2.trans sub)
  have claim : WhirAuxMask.readClaim o.preEta = WhirMultiProof.extValue wire.mask := by
    rw [← h.key,h.framed,WhirSharedPath.suffix,← List.append_assoc,WhirAuxMask.read_claim]
    rfl
  obtain ⟨key,eta,priorEq⟩ := WhirInitialReplay.endView pr pub a h good len
  change (first pr pub).get (decode pr pub.ctx (selectors pr pub) x
    (final z pr pub q fuel init u)) o.post (view pr o.post (requests pr pub) u) = _
  simp only [first,key,eta,priorEq,parent,word,WhirInitialReplay.restored pr pub a h good,
    claim,WhirFirstReader.state_eq pub a wire]
  rfl

def loss (q : ℕ) := 1 / (2 : ENNReal)^369 + ((price q + price q) +
    (price q + 2^36 * rate q 2))

theorem safe (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ loss q ∧
      ∀ w ∉ exc, ∀ a wire o r, Reached z pr pub q fuel init w a wire o r →
        Safe pr pub z q (final z pr pub q fuel init w) a wire o r := by
  let st := prog pr pub z q fuel init
  let c := aux pr pub z q
  let l := initial pr pub
  let l0 := constant l
  let l1 := loc1 pr l
  let l2 := loc2 pr l
  let l3 := loc3 pr l
  let p0 := first pr pub
  let p1 := carry pr 0 l0 p0 l1 c.first.toConfig Decoded.first
  let p2 := carry pr 1 l1 p1 l2 c.second.toConfig Decoded.second
  let p3 := carry pr 2 l2 p2 l3 c.third.toConfig Decoded.third
  let sel := selectors pr pub
  obtain ⟨e0,b0,h0⟩ := phase pub.ctx sel (step k) st 0 l0 p0 c.first l1 c.second.toConfig
    Decoded.first (by decide)
  obtain ⟨e1,b1,h1⟩ := phase pub.ctx sel (step k) st 1 l1 p1 c.second l2 c.third.toConfig
    Decoded.second (by decide)
  obtain ⟨e2,b2,h2⟩ := phase pub.ctx sel (step k) st 2 l2 p2 c.third l3 c.last
    Decoded.third (by decide)
  obtain ⟨e3,b3,h3⟩ := WhirCausalAlpha.charge pr pub.ctx sel (step k) st q 3 l3 p3 c.last
  let bad := {w | ¬ WhirCausalTrace.Ready pr pub z q fuel init w}
  refine ⟨(bad ∪ WhirTotalView.bad) ∪ ((e0 ∪ e1) ∪ (e2 ∪ e3)),
    (measure_union_le _ _).trans (add_le_add ?_ ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add b0 b1))
        ((measure_union_le _ _).trans (add_le_add b2 b3))))),?_⟩
  · exact (measure_union_le _ _).trans ((add_le_add
      (WhirCausalTrace.ready pr pub z q fuel init hq) WhirTotalView.null.le).trans (by rw [add_zero]))
  intro w outside a wire o r hit
  simp only [bad,Set.mem_ofPred_eq,Set.mem_union,not_or,not_not] at outside
  obtain ⟨⟨⟨stable,clean⟩,good⟩,⟨n0,n1⟩,n2,n3⟩ := outside
  obtain ⟨mid,rest⟩ := WhirCausalTrace.parts pr pub z q fuel init hit
  have len := WhirNonceOffsets.start pr pub (step k) st q mid
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a wire (step k) st q mid
  obtain ⟨x,hx,rest⟩ := split rest
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨_,hl,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have pos0 := WhirNonceLocator.beginAt len
  have pos1 := WhirNonceLocator.advance _ 0 hx pos0
  have pos2 := WhirNonceLocator.advance _ 1 hy pos1
  have pos3 := WhirNonceLocator.advance _ 2 hv pos2
  have read := WhirCausalTrace.correct pr pub z q fuel init hit clean
  let i := inst pub a wire (stage pub a wire o.batch o.lin o.fold) o.beta
  have auth := WhirCausalPull.first (step k) st (inst := i) (aux := c)
    (op := wire.proof.firstPath) o.eta clean acc.prepared hx
  have f0 := beginAt pr pub z q fuel init hit clean good
  obtain ⟨a0,g0,f1⟩ := h0 w n0 stable good hx pos0 pos1 f0 auth
    (dst := w1 pub (final z pr pub q fuel init w) wire) (fun x => (read x).2.1)
  obtain ⟨a1,g1,f2⟩ := h1 w n1 stable good hy pos1 pos2 f1
    (WhirCausalPull.middle (step k) st clean hy)
    (dst := w2 pub (final z pr pub q fuel init w) wire) (fun x => (read x).2.2.1)
  obtain ⟨a2,g2,f3⟩ := h2 w n2 stable good hv pos2 pos3 f2
    (WhirCausalPull.middle (step k) st clean hv)
    (dst := w3 pub (final z pr pub q fuel init w) wire) (fun x => (read x).2.2.2)
  exact ⟨a0,g0,a1,g1,a2,g2,h3 w n3 stable good hl pos3 f3⟩

theorem numeric (hq : q ≤ 2^46) : loss q ≤ 1 / 2^163 := by
  have eq : loss q = 1 / (2 : ENNReal)^369 + 2^36 * rate q 329 := by
    have add (a b : ℕ) : rate q (a+b) = rate q a + rate q b := by
      rw [rate,rate,rate,Nat.cast_add,ENNReal.add_div,mul_add]
    unfold loss price
    rw [show 329 = (2+107+(2+107))+(2+107+2) by decide,add,add,add,add,add]
    simp only [mul_add]
  have size : 2^36 * (2^46 * 329) * 2^164 ≤ WhirParameters.goldExt4Size := by
    decide +kernel
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  have main : (2 : ENNReal)^36 * rate q 329 ≤ 1 / 2^164 := by
    rw [rate,← mul_div_assoc,← mul_div_assoc,
      ENNReal.div_le_iff (by positivity) (by finiteness),
      mul_comm (1 / 2^164 : ENNReal),← mul_div_assoc,mul_one,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2^36)
      (Nat.mul_le_mul_right 329 hq))).trans size
  have minor : 1 / (2 : ENNReal)^369 ≤ 1 / 2^164 :=
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 164 ≤ 369)) _
  rw [eq]
  refine (add_le_add minor main).trans (le_of_eq ?_)
  rw [← ENNReal.add_div,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness),one_add_one_eq_two,← pow_succ,mul_one]

open WhirCausalQueries (cost sumPrice nonneg)

theorem combined_of_rat (q bits exponent : ℕ) (hq : q ≤ 2^bits)
    (bound : (1/2^130 : ℚ) + 2^bits * sumPrice g + 1/2^163 ≤ 1 / 2^exponent) :
    cost q g + 1 / 2^163 ≤ 1 / 2^exponent := by
  have pos : 0 ≤ (sumPrice g : ℝ) := by
    exact_mod_cast add_nonneg (add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _))
      (add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _))
  have h := WhirRomSecurity.ofReal_rat_le_of_le bound
  push_cast at h
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity)] at h
  simp only [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^130),
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^exponent),
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^163),ENNReal.ofReal_one,ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at h
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hq : (q : ENNReal) ≤ 2^bits) bot_le)) le_rfl).trans h

theorem combined (q : ℕ) (grind : g = 17 ∨ g = 18) (hq : q ≤ 2^46) :
    cost q g + 1 / 2^163 ≤ 1 / 2^(67+g) := by
  apply combined_of_rat q 46 (67+g) hq
  rcases grind with rfl | rfl <;> decide +kernel


theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ 1 / 2^(67+g) ∧
      ∀ w ∉ exc, ∀ a wire o r, Reached z pr pub q fuel init w a wire o r →
        Initial pr pub z q (final z pr pub q fuel init w) a wire o := by
  obtain ⟨e,sz,he⟩ := WhirCausalBack.machine pr pub z q fuel init hq
  obtain ⟨f,sf,hf⟩ := safe pr pub z q fuel init hq
  refine ⟨e ∪ f,(measure_union_le _ _).trans ((add_le_add sz (sf.trans (numeric q hq))).trans
    (combined q z.grind hq)),?_⟩
  intro w outside a wire o r hit
  exact he w (fun h => outside (.inl h)) a wire o r hit
    (hf w (fun h => outside (.inr h)) a wire o r hit)

end
end FormalProof4FHE.HasteBoots.WhirCausalSafety
