module
public import FormalProof4FHE.HasteBoots.WhirProbeSumcheck
public import FormalProof4FHE.HasteBoots.WhirScheduleRoots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeRound
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirSharedMachine (shared history)
open WhirPriorScalars (View rate Ready Request)
open WhirScalarRoots (Reads price)
open WhirGoldFour (K)
open WhirProbeFold (Limited)
open WhirOodBinding (BlockTrace Pulled Holds Root put canonical slots ShiftTrace)
open WhirSharedSumcheck (Trace State Shift backward dot gammaTag shift_back)
open WhirCandidateLedger (Slot)
open WhirAuxLinear (trap)
open WhirGamma (completed)
open WhirClassicalRounds (Certificate)
open WhirSharedSumcheck (alphaTag)
open WhirMainInner (Reader Round)
open WhirPublicRounds (message)
open WhirCosetEvaluation WhirFoldTransfer
open scoped Classical
noncomputable section

variable {S R : Type} {n N b k d E : ℕ} {agr : ℚ}
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ) (pr : Digest)

def Alpha (a : Reader b) (w : K) (k d A : ℕ) (u : World) :=
  (∀ (v : Fin (2^b) → WhirCosetFold.Block K k) (α : Fin k → K),
    Draws pr a.plan a.read u (history step q start u).2 k (vertices (inverses w k) v) α →
    ∀ target, A ≤ (sample w d v α target).card * 2^k → close w d A v α target) ∧
  ∀ (src : Root (d+k)) (α : Fin k → K) (s e : State K) target,
    BlockTrace step start q pr a.plan a.states message u src α s e →
    Pulled src α target → (put e target).Correct → Holds src s

def cost (q n b k : ℕ) := (price q n + rate q ((2^(b+k))^2*2^32-1)) +
  (2^36 : ENNReal) * (price q n + rate q 2)

theorem alpha (a : Cache → Reader b)
    (limited : Limited pr (fun c => (a c).r) (fun c => (a c).plan) (fun c => (a c).read) n ∧
      ∀ i, Limited pr (fun c => (a c).r) (fun c => (a c).plan) (fun c => (a c).states i) n)
    (cert : Certificate (2^(b+k)) (2^(d+k)) agr) (check : WhirOrdinary.Checked cert)
    {w : K} (width : b+k ≤ 20) (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1) :
    ∃ exc : Set World, law exc ≤ cost q n b k ∧
      ∀ u ∉ exc, Alpha step start q pr (a (cache step start q u)) w k d cert.A u := by
  obtain ⟨e,se,he⟩ := WhirProbeFold.adaptive step start q pr _ _ _ limited.1 cert check
    WhirGoldFour.two (by omega) pos half
  obtain ⟨f,sf,hf⟩ := WhirProbeSumcheck.block_sound (d := d) (k := k) step start q pr
    (fun c => (a c).r) (fun c => (a c).plan) (fun c => (a c).states) message limited.2
  exact ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),
    fun u out => ⟨he u (fun h => out (.inl h)),hf u (fun h => out (.inr h))⟩⟩

def Gamma (a : Round S R q b k d) (u : World) :=
  ∀ i c γ, ShiftTrace step start q pr a.plan (a.shifts) u i c γ →
    (c.next γ).Correct → c.base.Correct ∧ c.Points

def shift (q n : ℕ) := (2^36 : ENNReal) * (price q n + rate q 107)

theorem gamma (a : Cache → Round S R q b k d) (limited : WhirReaderRoots.Gamma pr a n) :
    ∃ exc : Set World, law exc ≤ shift q n ∧
      ∀ u ∉ exc, Gamma step start q pr (a (cache step start q u)) u :=
  WhirProbeSumcheck.shift_sound step start q pr (fun c => (a c).r)
    (fun c => (a c).plan) (fun c => (a c).shifts) limited

open WhirMainInner (Readers schedule)
open WhirMainProbe (cfg)
open WhirStageReader (Spec)

variable {g p r Q : ℕ} (ctx : Digest) (grind : g = 17 ∨ g = 18) (base : Readers S R Q) (spec : Spec p r)

def Checks (u : World) :=
  let readers := cfg step ctx pr grind base spec (cache step start Q u)
  let c := schedule pr grind base
  Alpha step start Q pr readers.first.toReader c.first.w 1 17 c.first.cert.A u ∧
  Gamma step start Q pr readers.first u ∧
  Alpha step start Q pr readers.second.toReader c.second.w 4 13 c.second.cert.A u ∧
  Gamma step start Q pr readers.second u ∧
  Alpha step start Q pr readers.third.toReader c.third.w 4 9 c.third.cert.A u ∧
  Gamma step start Q pr readers.third u ∧
  Alpha step start Q pr readers.last c.last.w 3 6 c.last.cert.A u

def total (q : ℕ) := cost q 0 19 1 +
  (shift q 1 +
  (cost q 2 15 4 +
  (shift q 3 +
  (cost q 4 13 4 +
  (shift q 5 +
  (cost q 6 12 3))))))

theorem all : ∃ exc : Set World, law exc ≤ total Q ∧
    ∀ u ∉ exc, Checks step start pr ctx grind base spec u := by
  let c := schedule pr grind base
  let readers := cfg step ctx pr grind base spec
  have l0 := WhirScheduleRoots.firstChecks step ctx pr grind base spec
  obtain ⟨a,sa,ha⟩ := alpha step start Q pr (fun old => (readers old).first.toReader) l0.1
    c.first.cert c.first.check (by decide) (by decide) c.first.half
  obtain ⟨b,sb,hb⟩ := gamma step start Q pr (fun old => (readers old).first) l0.2
  have l1 := WhirScheduleRoots.secondChecks step ctx pr grind base spec
  obtain ⟨ec,sc,hc⟩ := alpha step start Q pr (fun old => (readers old).second.toReader) l1.1
    c.second.cert c.second.check (by decide) (by decide) c.second.half
  obtain ⟨d,sd,hd⟩ := gamma step start Q pr (fun old => (readers old).second) l1.2
  have l2 := WhirScheduleRoots.thirdChecks step ctx pr grind base spec
  obtain ⟨e,se,he⟩ := alpha step start Q pr (fun old => (readers old).third.toReader) l2.1
    c.third.cert c.third.check (by decide) (by decide) c.third.half
  obtain ⟨f,sf,hf⟩ := gamma step start Q pr (fun old => (readers old).third) l2.2
  have l3 := WhirScheduleRoots.lastChecks step ctx pr grind base spec
  obtain ⟨h,sh,hh⟩ := alpha step start Q pr (fun old => (readers old).last) l3
    c.last.cert c.last.check (by decide) (by decide) c.last.half
  refine ⟨a ∪ (b ∪ (ec ∪ (d ∪ (e ∪ (f ∪ (h)))))),?_,?_⟩
  · exact (measure_union_le _ _).trans (add_le_add sa
      ((measure_union_le _ _).trans (add_le_add sb
      ((measure_union_le _ _).trans (add_le_add sc
      ((measure_union_le _ _).trans (add_le_add sd
      ((measure_union_le _ _).trans (add_le_add se
      ((measure_union_le _ _).trans (add_le_add sf
      (sh))))))))))))
  intro u out
  simp only [Set.mem_union,not_or] at out
  obtain ⟨na,nb,nc,nd,ne,nf,nh⟩ := out
  exact ⟨ha u na,hb u nb,hc u nc,hd u nd,he u ne,hf u nf,hh u nh⟩

end
end FormalProof4FHE.HasteBoots.WhirProbeRound
