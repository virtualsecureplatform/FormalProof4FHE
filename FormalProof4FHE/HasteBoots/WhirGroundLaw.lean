module
public import FormalProof4FHE.HasteBoots.WhirGroundQueries

@[expose] public section
/-! Exact with-replacement query law after a bounded nonce search.
The transcript may select a seed whose digest tests use the same oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirGroundLaw
open InputIndexedOracle NativeTranscript MeasureTheory ProbabilityTheory
open OracleSpec OracleComp
open WhirGroundQueries (answer mine follow unused unchanged exhausted exact_failure)
open WhirJointQueries (Seed Nonce queryInput positions positions_eq)
open WhirLogSelection (seen)
open WhirLifetimeSearch (path)
open NativeIndexRequest (typedDraws)
open scoped Classical
noncomputable section

variable (bits t : ℕ)

abbrev Draws (bits t : ℕ) := Fin t → Fin (2^bits)

def draws (s : Seed) (n : Nonce) (w : World) :=
  typedDraws bits t (block w (queryInput s n t) 0 (t*8))

theorem ordered (s : Seed) (n : Nonce) (w : World) :
    positions s n bits t w = (List.ofFn (draws bits t s n w)).map Fin.val := by
  change NativeIndexRequest.ordered _ _ (List.ofFn (block w (queryInput s n t) 0 (t*8))) = _
  rw [NativeIndexRequest.ordered_ofFn]
  rfl

theorem raw (x : Input) (event : (Fin (t*8) → Byte) → Prop) :
    law {w | event (block w x 0 (t*8))} =
      Pr{let bytes ← $ᵗ (Fin (t*8) → Byte)}[event bytes] := by
  let selected := Finset.univ.filter event
  have eq : (selected : Set (Fin (t*8) → Byte)) = {a | event a} := by
    ext
    simp [selected]
  let f := fun w => block w x 0 (t*8)
  have h : law.map f = uniformOn Set.univ :=
    finite_coordinates_uniform _ (CachedOracleResponse.shake_distinct x 0 (t*8))
  change law (f ⁻¹' {a | event a}) = _
  rw [← eq,← Measure.map_apply (show Measurable f from block_measurable _ _ _)
    selected.measurableSet,h,← Finset.coe_univ,uniformOn_apply_finset,Finset.univ_inter,
    SampleableType.prEvent_uniformSample,Finset.card_univ]

theorem uniform (fits : bits ≤ 64) (s : Seed) (n : Nonce) (e : Draws bits t → Prop) :
    law {w | e (draws bits t s n w)} = Pr{let d ← $ᵗ (Draws bits t)}[e d] :=
  (raw t (queryInput s n t) (fun bytes => e (typedDraws bits t bytes))).trans
    (NativeAtomicIndexLaw.uniform_draws bits t fits e)

variable (b : ℕ) (tr : Transcript) (q : ℕ)

def winner (w : World) := answer (mine b tr q) w

def selected (keep : Seed → Nonce → Prop) : Set World :=
  {w | let a := winner b tr q w
       a.2 ≠ none ∧ keep a.1 (a.2.getD 0)}

def sample (w : World) :=
  let a := winner b tr q w
  draws bits t a.1 (a.2.getD 0) w


theorem post {A : Type} (p : OracleProgram.Program A) (keep : A → Prop)
    (s : A → Seed) (n : A → Nonce) (fits : bits ≤ 64) (e : Draws bits t → Prop)
    (fresh : ∀ w, queryInput (s (answer p w)) (n (answer p w)) t ∉
      WhirMerkleCache.keys (path p w)) :
    law {w | keep (answer p w) ∧ e (draws bits t (s (answer p w)) (n (answer p w)) w)} =
      law {w | keep (answer p w)} * Pr{let d ← $ᵗ (Draws bits t)}[e d] := by
  refine follow p keep (fun a => {w | e (draws bits t (s a) (n a) w)})
    (Pr{let d ← $ᵗ (Draws bits t)}[e d]) ?_
  intro u _
  let l := path p u
  let a := answer p u
  let event := {w | e (draws bits t (s a) (n a) w)}
  change MeasurableSet event ∧ law (OraclePosterior.override (seen l) u ⁻¹' event) = _
  constructor
  · exact (block_measurable (queryInput (s a) (n a) t) 0 (t*8))
      (Set.to_countable {bytes | e (typedDraws bits t bytes)}).measurableSet
  · have same : OraclePosterior.override (seen l) u ⁻¹' event = event := by
      ext v
      simp only [event,Set.mem_preimage,Set.mem_ofPred_eq,draws]
      rw [unchanged l (queryInput (s a) (n a) t) (fresh u) u v]
    rw [same]
    exact uniform bits t fits (s a) (n a) e

/-- Keeping any subset of successful seed and nonce pairs preserves
the full vector distribution, with zero retained mass allowed. -/
theorem joint (fits : bits ≤ 64) (keep : Seed → Nonce → Prop) (e : Draws bits t → Prop) :
    law (selected b tr q keep ∩ {w | e (sample bits t b tr q w)}) =
      law (selected b tr q keep) * Pr{let d ← $ᵗ (Draws bits t)}[e d] := by
  unfold selected sample winner
  exact post bits t (mine b tr q) (fun a => a.2 ≠ none ∧ keep a.1 (a.2.getD 0))
    Prod.fst (fun a => a.2.getD 0) fits e (fun u => unused b tr q t u _)

theorem measurable_choice {A : Type} (p : OracleProgram.Program A) (e : A → Prop) :
    MeasurableSet {w | e (answer p w)} := by
  have eq : {w | e (answer p w)} =
      ⋃ l ∈ (WhirPreludeCases.logs (WhirLogSelection.record p)).filter
        (fun l => e (WhirLogSelection.chosen p l)), WhirAuxFinish.cell l := by
    ext w
    constructor
    · intro h
      have hl := WhirLifetimeSearch.member p w
      exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨hl,by
        rw [WhirLifetimeSearch.value]; exact h⟩,(WhirLifetimeSearch.on_path _ _ hl w).mpr rfl⟩
    intro h
    obtain ⟨l,m,hw⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨hl,ok⟩ := Finset.mem_filter.mp m
    change e (OracleProgram.run p (WhirSharedMachine.shared w)).run.1
    rw [WhirLogSelection.fixed p l hl w hw]
    exact ok
  rw [eq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => assignment_measurable _ _)

theorem measurable_exhausted : MeasurableSet (exhausted b tr q) :=
  measurable_choice (mine b tr q) (fun a => a.2 = none)

theorem success (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64) :
    law (selected b tr q (fun _ _ => True)) = 1 - WhirPowRetries.miss b ^ q := by
  have eq : selected b tr q (fun _ _ => True) = (exhausted b tr q)ᶜ := by
    ext w
    simp [selected,winner,exhausted]
  rw [eq,prob_compl_eq_one_sub (measurable_exhausted _ _ _),exact_failure b tr grind q fit]

def positionsAfter (w : World) :=
  let a := winner b tr q w
  positions a.1 (a.2.getD 0) bits t w

theorem list_law (fits : bits ≤ 64) (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64)
    (event : List ℕ → Prop) :
    law (selected b tr q (fun _ _ => True) ∩ {w | event (positionsAfter bits t b tr q w)}) =
      (1 - WhirPowRetries.miss b ^ q) *
      Pr{let d ← $ᵗ (Draws bits t)}[event ((List.ofFn d).map Fin.val)] := by
  have h := joint bits t b tr q fits (fun _ _ => True)
    (fun d => event ((List.ofFn d).map Fin.val))
  rw [success _ _ _ grind fit] at h
  simpa only [positionsAfter,ordered,sample] using h

theorem agreement {Symbol : Type} [DecidableEq Symbol]
    (fits : bits ≤ 64) (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64)
    (x y : Fin (2^bits) → Symbol) :
    law (selected b tr q (fun _ _ => True) ∩
      {w | ColumnOpening.Agrees x y (sample bits t b tr q w)}) =
      (1 - WhirPowRetries.miss b ^ q) *
        (((2^bits - hammingDist x y : ℕ) : ENNReal) / (2^bits)) ^ t := by
  rw [joint bits t b tr q fits _ (ColumnOpening.Agrees x y),success _ _ _ grind fit,
    ColumnOpening.probability_eq,Fintype.card_fin]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

end
end FormalProof4FHE.HasteBoots.WhirGroundLaw
