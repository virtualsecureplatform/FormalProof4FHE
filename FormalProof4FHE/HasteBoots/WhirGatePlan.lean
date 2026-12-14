module
public import FormalProof4FHE.HasteBoots.WhirGateLoop

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGatePlan
open WhirGoldFour (K)
open WhirGateLoop WhirGateReplay WhirGateTransfer WhirGateLayout WhirGateWire
open WhirGamma WhirSharedMachine WhirRowReplay WhirPriorScalars
open WhirAuxBatch (linTag)
open WhirStageReplay (Schedule)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
noncomputable section

variable {k r n m : ℕ} (pr : Digest)

abbrev count (r k : ℕ) := (k+(k+r))+1
def ri (r : ℕ) (i : Fin k) : Fin (count r k) := (Fin.castAdd (k+r) i).succ
def zi (r : ℕ) (i : Fin k) : Fin (count r k) := (Fin.natAdd k (Fin.castAdd r i)).succ
def oi (k : ℕ) (i : Fin r) : Fin (count r k) := (Fin.natAdd k (Fin.natAdd k i)).succ

def assemble {A : Type} (h : A) (x y : Fin k → A) (old : Fin r → A) : Fin (count r k) → A :=
  Fin.cons h (Fin.append x (Fin.append y old))

def plan (L k : ℕ) (old : Fin r → Request) :=
  assemble ⟨rhoTag,atR pr L k⟩ (fun i : Fin k => ⟨rTag,atR pr L i.val⟩)
    (fun i => ⟨zTag,atZ pr L k i.val⟩) old

def view (b : Batch k) (v : View r) := assemble b.rho b.rs b.zs v
def prior (k : ℕ) (v : View (count r k)) : View r := fun i => v (oi k i)

variable {u : World} {log : List Observation} {pre last all : Input}
    {v : View r} {L : ℕ} {old : Fin r → Request}

theorem from_record {tag : Input} {pos : ℕ} {x : K}
    (obs : Recorded pr u log all tag pos x) :
    if stop pr ⟨tag,pos⟩ ≤ all.length then
      WhirRowSearch.sampled pr tag (all.take pos) (shared u) x else x = 0 := by
  obtain ⟨le,_,f,st,done,eq,_⟩ := obs
  rw [stop,ite_eq_left le]
  exact ⟨f,st,_,done,eq⟩

variable (b : Batch k) (run : Run b pr u log pre last)

include run in
theorem ready (size : pre.length = L + stride pr linTag) (bound : k ≤ 12)
    (top : last <+: all) (h : Ready pr all old u v) :
    Ready pr all (plan pr L k old) u (view b v) := by
  obtain ⟨hr,hs,hz⟩ := reads b run top size bound
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact from_record pr hs
  · simp only [plan,view,assemble,Fin.cons_succ]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · rw [Fin.append_left,Fin.append_left]
      exact from_record pr (hr a)
    · rw [Fin.append_right,Fin.append_right]
      refine Fin.addCases (fun x => ?_) (fun x => ?_) a
      · rw [Fin.append_left,Fin.append_left]
        exact from_record pr (hz x)
      · rw [Fin.append_right,Fin.append_right]
        exact h x

variable [NeZero k]

structure Setup (r n m k : ℕ) where
  L : ℕ
  C : ℕ
  old : Fin r → Request
  roots : Input → WhirCacheAgreement.Commitments
  circuit : Input → View r → Circuit n m k
  other : Input → View (count r k) → WhirStageWeights.Other

variable (s : Setup r n m k)

def layout : Layout (count r k) n m k :=
  ⟨ri r,zi r,0,fun p w => s.circuit p (prior k w),WhirGateLoop.index pr s.L k,message⟩

def parse (xs : Input) (w : View (count r k)) : Batch k where
  y := readScalar (tailBytes 33 (xs.take (startR pr s.L)))
  polys := fun i => readFour (tailBytes 132 (xs.take (atZ pr s.L k i.val)))
  sent := readFour (tailBytes 132 xs)
  rs := fun i => w (ri r i)
  zs := fun i => w (zi r i)
  rho := w 0

def lengthB := startZ pr s.L k + k * delta pr + endSize

def stage : Schedule (count r k) n :=
  ⟨s.L,lengthB pr s,s.C,plan pr s.L k s.old,s.roots,
    fun xs w => book ((layout pr s).circuit xs w),
    fun xs _ w => terminal ((layout pr s).circuit (xs.take s.L)
      (back pr (plan pr s.L k s.old) s.L w)) (result (parse pr s xs w)),s.other⟩

include run in
theorem ordered (size : pre.length = s.L + stride pr linTag) (bound : k ≤ 12)
    (top : last <+: all) :
    Ordered pr (stage pr s) (layout pr s) u log all (result b) (poly b) := by
  obtain ⟨hr,hs,hz⟩ := reads b run top size bound
  constructor <;> simp only [Seen,stop,stage,layout,plan,assemble,ri,zi,
    Fin.cons_zero,Fin.cons_succ,Fin.append_left,Fin.append_right,result,true_and]
  · intro i
    unfold atR startR
    omega
  · exact hr
  · exact hs
  · exact hz
  · exact fun _ _ h => r_step pr s.L h
  · exact fun j => r_step pr s.L j.isLt
  · intro i
    unfold atZ startZ
    omega
  · exact fun _ _ h => z_step pr s.L h
  · exact index_r pr s.L
  · exact index_z pr s.L
  · intro i
    rw [truncate_at ((contained run.second i (z_in b run)).trans top) (z_pre b run size bound i),
      frames,read_poly]
    rfl

theorem four_tail (a label extra : Input) (p : Four) :
    readFour (tailBytes 132 (a ++ TranscriptFrame.encode ⟨1,label,extra ++ four p⟩)) = p := by
  have h := payload a label extra (four p)
  rw [four_size] at h
  rw [h,read_four]

theorem known (w : View (count r k)) (j : Fin (count r k))
    (le : stop pr ((stage pr s).plan j) ≤ lengthB pr s)
    (bc : lengthB pr s ≤ s.C) :
    WhirStageReplay.midView pr (stage pr s) w j = w j := by
  unfold WhirStageReplay.midView back
  split
  · split
    · rfl
    · exact absurd (le.trans bc) (by assumption)
  · exact absurd le (by assumption)

include run in
theorem restored (size : pre.length = s.L + stride pr linTag) (bound : k ≤ 12)
    (bc : lengthB pr s ≤ s.C) (v : View r) :
    parse pr s last (WhirStageReplay.midView pr (stage pr s) (view b v)) = b := by
  obtain ⟨hr,hs,hz⟩ := reads b run (List.prefix_refl last) size bound
  have len : last.length = lengthB pr s := last_len b run size bound
  have polys (i : Fin k) :
      readFour (tailBytes 132 (last.take (atZ pr s.L k i.val))) = b.polys i := by
    rw [truncate_at (contained run.second i (z_in b run)) (z_pre b run size bound i)]
    exact four_tail _ _ _ _
  have terminalBytes : readFour (tailBytes 132 last) = b.sent := by
    rw [run.finish]
    exact four_tail _ endTag [] _
  have scale : WhirStageReplay.midView pr (stage pr s) (view b v) 0 = b.rho := by
    rw [known pr s _ _ (by rw [← len]; exact hs.1) bc]
    rfl
  have rs (i : Fin k) :
      WhirStageReplay.midView pr (stage pr s) (view b v) (ri r i) = b.rs i := by
    rw [known pr s _ _ (by
      simp only [stage,plan,assemble,ri,Fin.cons_succ,Fin.append_left,stop,← len]
      exact (hr i).1) bc]
    simp only [view,assemble,ri,Fin.cons_succ,Fin.append_left]
  have zs (i : Fin k) :
      WhirStageReplay.midView pr (stage pr s) (view b v) (zi r i) = b.zs i := by
    rw [known pr s _ _ (by
      simp only [stage,plan,assemble,zi,Fin.cons_succ,Fin.append_right,Fin.append_left,stop,← len]
      exact (hz i).1) bc]
    simp only [view,assemble,zi,Fin.cons_succ,Fin.append_right,Fin.append_left]
  simp only [parse,decode_y b run size,polys,terminalBytes,scale,rs,zs]

open WhirGateCubic (Correct)
open WhirSharedSumcheck (State etaTag)
open WhirCacheAgreement (oldAt)
open WhirOodBinding (Auxiliary Chain)
open WhirBatchBridge (Mask packet)
open WhirEtaBase (Extraction cross)
open WhirMultiProof (Cache mixed)
open WhirStageReplay (Trace ve earlyView midView)
open MeasureTheory

theorem original (v : View r) (lb : s.L ≤ lengthB pr s) (bc : lengthB pr s ≤ s.C) :
    prior k (earlyView pr (stage pr s) (view b v)) = back pr s.old s.L v := by
  change (stage pr s).L ≤ (stage pr s).B at lb
  change (stage pr s).B ≤ (stage pr s).C at bc
  rw [earlyView,midView,back_back pr (stage pr s) _ lb,back_back pr (stage pr s) _ (lb.trans bc)]
  funext i
  simp only [prior,back,stage,plan,view,assemble,oi,Fin.cons_succ,Fin.append_right]

variable {g : ℕ} {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (mask : Input → Cache → View (count r k+3) → Mask)

theorem sound (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ budget q n ∧ ∀ w ∉ exc,
      WhirAuthenticatedChain.All step start q slots w ∧
      ∀ (tr : Trace pr w (history step q start w).2 s.L (lengthB pr s) s.C) (v : View r) (data : Batch k),
        let pe := tr.c ++ tr.gap''
        let old := oldAt step start q pr etaTag pe w
        let p := packet (s.roots tr.p) old (WhirStageReplay.values pr (stage pr s) tr (view data v))
          tr.beta (mask pe old (ve pr (stage pr s) tr (view data v)))
        let c := s.circuit tr.p (back pr s.old s.L v)
        Ready pr pe s.old w v → Checks data →
        Run data pr w (history step q start w).2 tr.a (tr.a ++ tr.gap) →
        WhirCacheAgreement.All (s.roots tr.p) old (WhirMerkleCache.cache step start q w) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims tr.eta →
          Chain step start q aux w ⟨aux.first.src (mixed p.base p.mask p.ctx tr.eta),state⟩ →
          ∃ ext : Extraction (p.frame aux.first.toConfig),
            (cross ext p.weights p.sent).actual = p.sent ∧
            ((terminal c (result data)).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by
  obtain ⟨e,se,he⟩ := WhirGateReplay.sound pr (stage pr s) (layout pr s) step start q mask aux slots hq threshold
  refine ⟨e,se,?_⟩
  intro w out
  obtain ⟨auth,h⟩ := he w out
  refine ⟨auth,?_⟩
  intro tr v data pe old p c prev checks path
  have size := (receipt tr.lin).1
  rw [tr.lp] at size
  have bound := rounds c.capacity
  have top : tr.a ++ tr.gap <+: pe :=
    (receipt tr.fold).2.trans ((List.prefix_append _ tr.gap').trans
      ((receipt tr.stage).2.trans (List.prefix_append _ tr.gap'')))
  have big := ready pr data path size bound top prev
  have lb : s.L ≤ lengthB pr s := by
    have mid := tr.lm
    rw [List.length_append] at mid
    omega
  have bc : lengthB pr s ≤ s.C := by
    have le := (receipt tr.fold).2.length_le
    have mid := tr.lm
    have endLen := tr.lb
    rw [List.length_append] at endLen
    omega
  have sameC : (layout pr s).circuit tr.p (earlyView pr (stage pr s) (view data v)) = c :=
    congrArg (s.circuit tr.p) (original pr data s v lb bc)
  have stageEq := WhirStageReplay.replay pr (stage pr s) tr (view data v) big
  have term : (stage pr s).last (tr.a ++ tr.gap) tr.z (midView pr (stage pr s) (view data v)) =
      terminal c (result data) := by
    change terminal ((layout pr s).circuit ((tr.a ++ tr.gap).take s.L)
      (earlyView pr (stage pr s) (view data v)))
      (result (parse pr s (tr.a ++ tr.gap) (midView pr (stage pr s) (view data v)))) = _
    have mid : (tr.a ++ tr.gap).take s.L = tr.p := stageEq.mid
    rw [mid,sameC,restored pr data path s size bound bc v]
  have ok := h tr (view data v) (result data) (poly data) (claim data) big
  rw [sameC] at ok
  exact ok term checks.1 (recurrence data checks) (ordered pr data path s size bound top)

end
end FormalProof4FHE.HasteBoots.WhirGatePlan
