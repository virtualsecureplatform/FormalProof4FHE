module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarReader
public import FormalProof4FHE.HasteBoots.WhirHonestNonceScope
public import FormalProof4FHE.HasteBoots.WhirProbeRound

@[expose] public section
/-! Local tests on the actual framed challenge streams. The selected
reader and the cache targets may both depend on the recorded prefix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarTests
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirSharedMachine (shared history)
open WhirPriorScalars (View rate Ready Request)
open WhirScalarRoots (price)
open WhirGoldFour (K)
open WhirProbeFold (Limited)
open WhirOodBinding (slots)
open WhirSharedSumcheck (State Shift alphaTag gammaTag)
open WhirAuxLinear (trap)
open WhirGamma (completed)
open WhirClassicalRounds (Certificate)
open WhirMainInner (Reader Round)
open WhirPublicRounds (message)
open WhirAgreement WhirCosetEvaluation WhirFoldTransfer
open WhirHonestNonceScope (Guarded scalarFresh)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open OracleProgram (Program)
open OracleProgramMachine (step)
open WhirProbeRound (cost shift)
open scoped Classical
noncomputable section

variable {X Y : Type} {b k d n r q : ℕ} {agr : ℚ}
    (p : Program X) (f : X → Program Y) (Q : ℕ) (pr : Digest)

def Clean {A : Type} (tag : Input) (plan : Fin r → Request)
    (read : Input → View r → A) (bad : Input → A → K → Prop)
    (u : World) (log : List Observation) :=
  ∀ key post z, key.head? = some 0 → completed pr tag key post z (shared u) log →
    ∀ v, Ready pr key plan u v → ¬ bad key (read key v) z

theorem localTrial (guard : Guarded p) {A : Type} (tag : Input) (label : tag = alphaTag ∨ tag = gammaTag)
    (r : X → Cache → ℕ) (plan : ∀ x c, Fin (r x c) → Request)
    (read : ∀ x c, Input → View (r x c) → A)
    (limited : ∀ x, Limited pr (r x) (plan x) (read x) n)
    (bad : Input → A → K → Prop) (E : ℕ)
    (small : ∀ pre a, (univ.filter (bad pre a)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ price Q n + rate Q E ∧
      ∀ u ∉ exc, (path p u).length ≤ Q →
        let joint := OracleProgram.bind p f
        let c := cache step joint Q u
        let x := answer p u
        Clean pr tag (plan x c) (read x c) bad u (history step Q joint u).2 := by
  obtain ⟨e,h,ok⟩ := WhirHonestScalarReader.charge p f Q pr tag r plan read limited bad E small
  exact ⟨e,h,fun u out le key post z head =>
    ok u out le key post z (scalarFresh guard u pr tag key head label)⟩

def layer (w : K) (k d A : ℕ) (_ : Input) (v : Frame (2^b)) :=
  layerBad (WhirAgreement.code (domain (w^(2^k)) b) (2^d-1) (blocks A k)) (base v.2) (delta v.2)

def gap (key : Input) (s : State K) := trap (s.gap (message key))

def Alpha (a : Reader b) (w : K) (k d A : ℕ) (u : World) (log : List Observation) :=
  Clean pr alphaTag a.plan a.read (layer w k d A) u log ∧
    ∀ i, Clean pr alphaTag a.plan (a.states i) gap u log

def Gamma {S R : Type} (a : Round S R q b k d) (u : World) (log : List Observation) :=
  ∀ i, Clean pr gammaTag a.plan (a.shifts i) (fun _ => WhirProbeSumcheck.fails) u log

theorem alpha (guard : Guarded p) (a : X → Cache → Reader b)
    (limited : ∀ x, Limited pr (fun c => (a x c).r) (fun c => (a x c).plan) (fun c => (a x c).read) n ∧
      ∀ i, Limited pr (fun c => (a x c).r) (fun c => (a x c).plan) (fun c => (a x c).states i) n)
    (cert : Certificate (2^(b+k)) (2^(d+k)) agr) (check : WhirOrdinary.Checked cert)
    {w : K} (width : b+k ≤ 20) (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1) :
    ∃ exc : Set World, law exc ≤ cost Q n b k ∧
      ∀ u ∉ exc, (path p u).length ≤ Q →
        let joint := OracleProgram.bind p f
        Alpha pr (a (answer p u) (cache step joint Q u)) w k d cert.A u (history step Q joint u).2 := by
  have two := WhirGoldFour.two
  have width' : b+k ≤ 64 := by omega
  have full : Function.Injective (domain w (b+k)) := by
    simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0) (w := w) two width' pos half
  have line := WhirOrdinary.gold_line cert _ full check.1 check.2.1 check.2.2.1 check.2.2.2
  have lo := (WhirClassicalRounds.numeric cert).1.1
  have ap : 0 < cert.A := lt_of_lt_of_le (by positivity) lo
  have bound := compressed width' half full (WhirCosetEvaluation.injective two width' pos half)
    (needed lo) ((blocks_iff ap).mp le_rfl) line
  obtain ⟨e,se,he⟩ := localTrial p f Q pr guard alphaTag (.inl rfl)
    (fun x c => (a x c).r) (fun x c => (a x c).plan) (fun x c => (a x c).read)
    (fun x => (limited x).1) (layer w k d cert.A) _ (fun _ _ => layer_bound bound _ _)
  obtain ⟨g,sg,hg⟩ := slots _ (price Q n + rate Q 2) fun i =>
    localTrial p f Q pr guard alphaTag (.inl rfl)
      (fun x c => (a x c).r) (fun x c => (a x c).plan) (fun x c => (a x c).states i)
      (fun x => (limited x).2 i) gap 2 (fun _ _ => WhirAuxLinear.count _)
  exact ⟨e ∪ g,(measure_union_le _ _).trans (add_le_add se sg),fun u out le =>
    ⟨he u (fun h => out (.inl h)) le,fun i => hg u (fun h => out (.inr h)) i le⟩⟩

theorem gamma {S R : Type} (guard : Guarded p) (a : X → Cache → Round S R q b k d)
    (limited : ∀ x, WhirReaderRoots.Gamma pr (a x) n) :
    ∃ exc : Set World, law exc ≤ shift Q n ∧
      ∀ u ∉ exc, (path p u).length ≤ Q →
        let joint := OracleProgram.bind p f
        Gamma pr (a (answer p u) (cache step joint Q u)) u (history step Q joint u).2 := by
  obtain ⟨e,se,he⟩ := slots _ (price Q n + rate Q 107) fun i =>
    localTrial p f Q pr guard gammaTag (.inr rfl)
      (fun x c => (a x c).r) (fun x c => (a x c).plan) (fun x c => (a x c).shifts i)
      (fun x => limited x i) (fun _ => WhirProbeSumcheck.fails) 107 (fun _ => WhirProbeSumcheck.small)
  exact ⟨e,se,fun u out le i => he u out i le⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarTests
