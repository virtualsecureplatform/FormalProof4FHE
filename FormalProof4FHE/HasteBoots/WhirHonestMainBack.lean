module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarSchedule
public import FormalProof4FHE.HasteBoots.WhirHonestMainObserved
public import FormalProof4FHE.HasteBoots.WhirHonestMainPrice

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestMainBack
open WhirProbeBack (reader)
open WhirHonestMainSchedule (Sound)
open WhirMainFold (Edge)
open WhirMainInner (Reader Round Readers schedule)
open WhirHonestMainChain (Connects Ends Chain)
open WhirProbeRound (Alpha Gamma)
open WhirJointQueries (queryInput)
open WhirProbeUnique (Unique)
open WhirStageReader (Spec)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirMainProbe (cfg)
open WhirGoldFour (K)
open WhirCandidateLedger (Slot)
open WhirFoldTransfer WhirCosetEvaluation WhirPriorScalars
open WhirOodBinding (Root Node Ticket source attempt BlockTrace NextCheck cap put row)
open WhirSharedSumcheck (Shift State)
open WhirClassicalRounds (Certificate)
open WhirJointQueries (Log)
open WhirCosetFold (Block)
open Finset MeasureTheory InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {S R : Type} {b k d r t g : ℕ} {agr : ℚ}
    (profile : Digest) (plan : Fin r → Request)
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)


def Test (pick : Fin (q+1) → Log (S ⊕ R) → Attempt b k)
    (w : K) (d t g A : ℕ) (u : World) :=
  ∀ a : Attempt b k, WhirHonestAdaptivePrefix.Framed u a.seed → 728 < (queryInput a.seed a.nonce t).length →
    covered step start q pick t a u →
    valid w d t g a u → A ≤ (sample w d a.word a.alpha a.target).card * 2^k

open WhirSharedMachine (history)
open WhirHonestScalarLoop (block shift)

private theorem transfer (a : Reader b) (w : K) (A : ℕ) (u : World)
    (hf : Alpha step start q profile a w k d A u ∨
      WhirHonestScalarTests.Alpha profile a w k d A u (history step q start u).2)
    (width : b+k ≤ 20) (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1) (lo : 2^(d+k) ≤ A)
    {word : Fin (2^b) → Block K k} {α : Fin k → K} {s e : State K} {src : Root (d+k)}
    (run : BlockTrace step start q profile a.plan a.states WhirPublicRounds.message u src α s e)
    (draws : Draws profile a.plan a.read u (history step q start u).2 k
      (vertices (inverses w k) word) α)
    (folded : WhirHonestScalarLoop.Block profile a u (history step q start u).2 src w word α s e) :
    (∀ target, A ≤ (sample w d word α target).card * 2^k → close w d A word α target) ∧
    ∀ target, WhirOodBinding.Pulled src α target → (put e target).Correct → WhirOodBinding.Holds src s := by
  rcases hf with old | framed
  · exact ⟨old.1 _ _ draws,fun target => old.2 _ _ _ _ target run⟩
  exact block profile a u _ src w A framed width pos half lo folded

theorem connect (c : Edge S R q b k d t g) (u : World)
    (msg : c.msg = WhirPublicRounds.message)
    (ha : ∀ v, Unique step start c.profile q u (fun pre => c.dst pre v))
    (hb : Test step start q (fun i h => attempt c.dst (c.pick i h)) c.w d t g c.cert.A u)
    (hf : Alpha step start q c.profile (reader q c).toReader c.w k d c.cert.A u ∨
      WhirHonestScalarTests.Alpha c.profile (reader q c).toReader c.w k d c.cert.A u (history step q start u).2)
    (hj : Gamma step start q c.profile (reader q c) u ∨
      WhirHonestScalarTests.Gamma c.profile (reader q c) u (history step q start u).2) :
    ∀ x y, Connects step start q c u x y → y.ok → x.ok := by
  rintro x y ⟨ticket,e,framed,long,hx,hy,run,folded,checked⟩ endOk
  rw [msg] at run
  unfold Node.ok at endOk ⊢
  rw [hx]
  rw [hy] at endOk
  obtain ⟨i,near,ok⟩ := endOk
  obtain ⟨s,γ,receipt,tr,before,after⟩ := checked i near
  rw [← after] at ok
  have shifted : s.base.Correct ∧ s.Points := by
    rcases hj with old | framed
    · obtain ⟨key,post,v,_,ready,read,done,count⟩ := tr
      exact old i s γ ⟨key,post,v,ready,read,done,count⟩ ok
    exact shift c.profile u _ (reader q c) framed tr ok
  obtain ⟨base,pts⟩ := shifted
  obtain ⟨_,⟨post,done⟩,covered,draws,links⟩ := receipt
  obtain ⟨_,_,vars,size,⟨l,_,pt,claim⟩,_⟩ := id links
  have eq := WhirOodBinding.shift_eval size pts l
  rw [vars,pt,claim] at eq
  have sel := ha ticket.view ticket.pre post ticket.z done
    s.base.row (by rw [before]; exact near) ticket.y eq
  have same : ∀ j < 2^d, (attempt c.dst ticket).target j = s.base.row j := by
    simp only [attempt,sel]
    exact WhirOodBinding.represents_poly d s.base.row
  obtain ⟨close,back⟩ := transfer c.profile step start q (reader q c).toReader c.w c.cert.A u
    hf c.width c.pos c.half (WhirClassicalRounds.numeric c.cert).1.1 run draws folded
  have ex := close _ (hb (attempt c.dst ticket) framed long
    (WhirOodBinding.coverage_target step start q c.dst c.pick covered)
    (WhirOodBinding.from_shift c.dst links pts same))
  have pulled := WhirOodBinding.pull c.cert c.limit c.half c.width c.pos ex same
  rw [before] at base pulled
  exact back _ pulled base


theorem terminal (c : WhirOodBinding.Config b k d t g)
    (pick : Fin (q+1) → Log (S ⊕ R) → Attempt b k) (u : World)
    (msg : c.msg = WhirPublicRounds.message)
    (test : Test step start q pick c.w d t g c.cert.A u)
    (hf : Alpha step start q c.profile ⟨c.r,c.plan,c.read,c.states,c.msg⟩ c.w k d c.cert.A u ∨
      WhirHonestScalarTests.Alpha c.profile (WhirHonestScalarSegment.terminalReader c)
        c.w k d c.cert.A u (history step q start u).2) :
    ∀ x, Ends step start q pick c u x → x.ok := by
  rintro x ⟨a,e,framed,long,hx,run,folded,cover,draws,ok,eq⟩
  unfold Node.ok
  rw [hx]
  rw [msg] at run
  obtain ⟨close,back⟩ := transfer c.profile step start q (WhirHonestScalarSegment.terminalReader c)
    c.w c.cert.A u hf (c.params.2.1.trans (by decide)) c.params.1 c.half
    (WhirClassicalRounds.numeric c.cert).1.1 run draws folded
  have ex := close a.target (test a framed long cover ok)
  exact back a.target
    (WhirOodBinding.pull c.cert c.limit c.half _ _ ex (fun _ _ => rfl)) eq

end
section
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageReader (Spec)
open WhirMainInner (Readers schedule)
open WhirMainProbe (cfg)
open WhirHonestMainChain (Chain)
open WhirHonestMainChecks (fixed)
open WhirMerkleCache (cache)
open WhirVeilOffsets (tailEnd Sound)
open WhirHonestMainFixed (unique veil)
noncomputable section

variable {S R : Type} {g p m : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (ctx pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (spec : Spec p m)

def Checks (u : World) :=
  WhirHonestMainSchedule.Checks step start ctx pr grind base spec u ∧
  (WhirProbeRound.Checks step start pr ctx grind base spec u ∨
    WhirHonestScalarSchedule.FramedChecks pr ctx grind step start base spec u)

private theorem distribute {a b c d e f g h i j k l m n : Prop}
    (ok : (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g) ∨ (h ∧ i ∧ j ∧ k ∧ l ∧ m ∧ n)) :
    (a ∨ h) ∧ (b ∨ i) ∧ (c ∨ j) ∧ (d ∨ k) ∧ (e ∨ l) ∧ (f ∨ m) ∧ (g ∨ n) := by
  rcases ok with ⟨a,b,c,d,e,f,g⟩ | ⟨a,b,c,d,e,f,g⟩
  · exact ⟨.inl a,.inl b,.inl c,.inl d,.inl e,.inl f,.inl g⟩
  exact ⟨.inr a,.inr b,.inr c,.inr d,.inr e,.inr f,.inr g⟩

set_option maxHeartbeats 600000 in
theorem protect {p₀ r₀ : ℕ} (ref : Spec p₀ r₀) :
    ∃ e : Set World, law e ≤ fixed q ∧
      ∀ u ∉ e, ∀ {p m : ℕ} (spec : Spec p m), tailEnd pr spec = tailEnd pr ref →
        Sound pr spec step start q u ∧
        (Checks step start q ctx pr grind base spec u → ∀ v,
          let a := cfg step ctx pr grind base spec (cache step start q u)
          Chain step start q pr grind a u (WhirMainInner.node pr grind a v) → WhirMainInner.Inner v) := by
  obtain ⟨e,se,he⟩ := unique step start q pr ctx grind base
  obtain ⟨f,sf,hf⟩ := veil step start q pr ref
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro u out p m spec same
  refine ⟨hf u (fun h => out (.inr h)) spec same,?_⟩
  intro ok v a run
  obtain ⟨t1,t2,t3,t4⟩ := ok.1
  obtain ⟨o1,o2,o3⟩ := he u (fun h => out (.inl h)) spec
  obtain ⟨a1,g1,a2,g2,a3,g3,a4⟩ := distribute ok.2
  obtain ⟨y,z,l,x1,x2,x3,x4⟩ := run
  let c := schedule pr grind a
  apply WhirMainInner.recover pr grind a v
  apply connect step start q c.first u rfl (fun _ => o1) t1 a1 g1 _ _ x1
  apply connect step start q c.second u rfl (fun _ => o2) t2 a2 g2 _ _ x2
  apply connect step start q (WhirMainChecks.third pr grind a) u rfl (fun _ => o3) t3 a3 g3 _ _ x3
  exact terminal step start q c.last c.pick u rfl t4 a4 _ x4
end

end
open WhirFalseOpening (bad)
open WhirHonestMainObserved (chain)
open WhirMainRaw (full complete)
noncomputable section
open WhirStageReader (Spec Package stages)
open WhirMainStages (Machine bits)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory InputIndexedOracle NativeTranscript
open WhirLookupRegistration (Setup Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkVerifier (Output)
open WhirCausalVerifier (program)
open WhirRepresentative (step)
open WhirReaderChoice (Plan)
open WhirPreludeCases (tape)
open WhirPacketMass (logs weight mass)
open WhirMerkleCache (past stable)
open WhirChosenAudit (fails)
open WhirLogReplay (raw execution passed)
open WhirMainInner (Inner)
open WhirMainStages (opening)
open WhirStageAudit (Pair)
open WhirMainReconstruct (readers)
open WhirMultiProof (Collision)
open WhirMerkleCache (cache)

variable {br ks : Setup} {n m k rl rr pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) (q fuel : ℕ)
    (packets : Parent → Package l z br ks n m k)
    (x y : Machine k q) (lc rc : Digest)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))


open WhirHonestMainPrice (paid)
open WhirVeilOffsets (tailEnd)

def Headers (w : World) :=
  ∀ parent p o, (history (step k) q prog w).1 = .inr (some (parent,p,o)) →
    (packets parent).left.payload.head.head? = some 0 ∧
    (packets parent).right.payload.head.head? = some 0

theorem price :
    ∃ e : Set World, law e ≤ paid q ∧
      ∀ w ∉ e, ∀ {pl' pk' rl' rr' : ℕ} (a : Spec pl' rl') (b : Spec pk' rr'),
      tailEnd pr a = tailEnd pr l → tailEnd pr b = tailEnd pr z →
      Checks (step k) prog q lc pr (bits pow18) x a w →
      Checks (step k) prog q rc pr (bits pow18) y b w →
      ∀ {br ks : Setup} {n m : ℕ} (pkg : Parent → Package a b br ks n m k) (fuel : ℕ),
      Headers a b q pkg prog w → w ∉ bad a b pow18 pr q fuel pkg x y lc rc prog := by
  obtain ⟨el,sl,hl⟩ := protect (step k) prog q lc pr (bits pow18) x l
  obtain ⟨er,sr,hr⟩ := protect (step k) prog q rc pr (bits pow18) y z
  have safe : law {u | Collision (cache (step k) prog q u)} ≤ WhirAuthenticatedChain.cost q := by
    refine (measure_mono ?_).trans (WhirMerkleCache.bound (step k) prog q
      (fun _ _ => ∅) q (2^16) le_rfl (by intro u; simp [WhirMerkleCache.chosen]))
    exact fun _ h => Or.inl h
  have timing := WhirSeedPrefix.bound (step k) prog q 32 le_rfl
  let lost := {u | Collision (cache (step k) prog q u)}
  let allBad := WhirTotalView.bad ∪ ((el ∪ er) ∪ (lost ∪ WhirSeedPrefix.bad (step k) prog q 32))
  refine ⟨allBad,(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,zero_add]
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add sl sr))
      ((measure_union_le _ _).trans (add_le_add safe timing)))
  intro w outside pl' pk' rl' rr' a b eqL eqR checkL checkR br ks n m pkg fuel
  rintro heads ⟨parent,p,o,hit,draws,fail⟩
  obtain ⟨left,right⟩ := heads parent p o hit
  simp only [allBad,lost,Set.mem_union,Set.mem_ofPred_eq,not_or] at outside
  obtain ⟨good,⟨ol,orr⟩,clean,timely⟩ := outside
  obtain ⟨leftSound,one⟩ := hl w ol a eqL
  obtain ⟨rightSound,two⟩ := hr w orr b eqR
  rcases fail with ⟨run,no⟩ | ⟨run,no⟩
  · exact no (one checkL _ (chain (step k) prog w lc fuel pr (bits pow18) x a (full (cache (step k) prog q w))
      (pkg parent).leftWidth _ left draws.1 good timely clean leftSound
      (complete _ _ _ _ _ _ _ _ _ _ run)))
  · exact no (two checkR _ (chain (step k) prog w rc fuel pr (bits pow18) y b (full (cache (step k) prog q w))
      (pkg parent).rightWidth _ right draws.2 good timely clean rightSound
      (complete _ _ _ _ _ _ _ _ _ _ run)))

end
end FormalProof4FHE.HasteBoots.WhirHonestMainBack
