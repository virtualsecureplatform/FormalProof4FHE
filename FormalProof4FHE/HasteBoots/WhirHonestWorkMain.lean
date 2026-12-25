module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkOpen
public import FormalProof4FHE.HasteBoots.WhirHonestWorkTree
public import FormalProof4FHE.HasteBoots.WhirHonestWorkVerifier
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCost

@[expose] public section
/-! A uniform trial bound for the main WHIR verifier independent of the group count. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkMain
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirHonestCompleteRound (draws)
open WhirHonestWorkOpen (series auth)
open WhirMainWire (Wire first verify)
open WhirLiftCache (Groups)
open WhirStageReader (Spec Message)
open WhirMainInner (Readers)
open NativeBabyBearLookupLogBudget (Entries)
open WhirForkExecution (Check next)
open WhirHonestWorkVerifier (log append separated)
open WhirHonestWorkFocus (relevant)
open WhirHonestQueryRank (inputs)
open WhirHonestNonceScope (Separated blank seq)
open scoped Classical
noncomputable section

variable {A B : Type} (w : World) (t : ℕ)

def Trials (p : OracleProgram.Program A) (n : ℕ) :=
  (inputs (relevant t) (log p w)).card ≤ n

theorem length {p : OracleProgram.Program A} {n : ℕ} (h : Entries p (shared w) n) :
    Trials w t p n :=
  (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans
    ((List.length_filterMap_le _ _).trans h))

theorem zero {p : OracleProgram.Program A} (h : Separated p) : Trials w t p 0 := by
  rw [Trials,separated _ w t h,Finset.card_empty]

theorem combine {p : Check A} {f : A → Check B} {n m : ℕ} (h : Trials w t p n)
    (rest : ∀ a, Trials w t (f a) m) : Trials w t (next p f) (n+m) := by
  unfold Trials next
  rw [append]
  refine (WhirHonestWorkVerifier.add _ _ _).trans (Nat.add_le_add h ?_)
  cases WhirHonestAdaptivePlan.value p w with
  | none => exact length w t (Entries.pure _ _ _)
  | some a => exact rest a

theorem preserve {p : Check A} {f : A → Check B} {n : ℕ} (h : Trials w t p n)
    (rest : ∀ a, Separated (f a)) : Trials w t (next p f) n :=
  combine (m := 0) w t h fun a => zero w t (rest a)

theorem skip {A B : Type} {p : Check A} {f : A → Check B} {n : ℕ}
    (h : WhirHonestNonceScope.Separated p) (rest : ∀ a, Trials w t (f a) n) :
    Trials w t (next p f) n := by
  simpa only [Nat.zero_add] using combine w t (zero w t h) rest

theorem exchange (pr : Digest) (r fuel b count g : ℕ) (msg : WhirProofRounds.Message)
    (pre : Input) : Trials w t (WhirProofRounds.exchange pr r fuel b count g msg pre) 5 := by
  unfold WhirProofRounds.exchange
  apply skip w t (WhirHonestNonceScope.draw _ _ _ _)
  intro
  apply preserve w t (length w t (draws _ _ _ _ _ _))
  intro
  exact seq (WhirHonestNonceScope.draw _ _ _ _) fun _ => blank _

theorem segment {S R : Type} {q b k d count g : ℕ}
    (edge : WhirMainFold.Edge S R q b k d count g)
    (round fuel : ℕ) (s : WhirSharedSumcheck.State K) (pre : Input) (st : WhirProofLoop.Stage k) :
    Trials w t (WhirMainSegment.program edge round fuel s pre st) 5 := by
  unfold WhirMainSegment.program
  apply skip w t (series _ _ _ _ _ _ _ _)
  intro
  exact preserve w t (exchange _ _ _ _ _ _ _ _ _ _) fun _ => blank _

variable {S R : Type} {q g m p r : ℕ} (ctx pr : Digest) (fuel : ℕ)
    (G : Groups m r) (grind : g = 17 ∨ g = 18) (base : Readers S R q)
    (spec : Spec p r) (msg : Message spec) (data : Wire G)

theorem start (e : WhirMainFold.Edge S R q 19 1 17 106 g) :
    Trials w t (first ctx fuel pr spec msg G data e) 5 := by
  unfold first WhirForkExecution.guard
  split
  · apply preserve w t (segment _ _ _ _ _ _ _ _)
    intro
    unfold WhirMainChecks.batch
    exact seq (seq (WhirHonestWorkTree.columns _ _ _ _ _) fun _ =>
      seq (WhirHonestNonceScope.draw _ _ _ _) fun _ => WhirHonestWorkTree.gate (blank _))
      fun _ => blank _
  · exact length w t (Entries.pure _ _ _)

theorem middle {b k d count : ℕ} (edge : WhirMainFold.Edge S R q b k d count g)
    (round : ℕ) (st : WhirProofLoop.Stage k) (op : WhirProofRounds.Opening k)
    (x : WhirMainWire.Cursor) : Trials w t (WhirMainWire.middle ctx fuel edge round st op x) 5 := by
  unfold WhirMainWire.middle
  apply preserve w t (segment _ _ _ _ _ _ _ _)
  exact fun _ => seq (auth _ _ _ _ _ _) fun _ => blank _

theorem total : Trials w t (verify ctx fuel pr grind base spec msg G data) 20 := by
  unfold verify
  apply combine (m := 15) w t (start _ _ _ _ _ _ _ _ _ _)
  intro
  apply combine (m := 10) w t (middle _ _ _ _ _ _ _ _ _)
  intro
  apply combine (m := 5) w t (middle _ _ _ _ _ _ _ _ _)
  intro
  unfold WhirMainWire.last
  apply skip w t (series _ _ _ _ _ _ _ _)
  intro
  unfold WhirMainOpenings.finish
  apply preserve w t (length w t (draws _ _ _ _ _ _))
  intro
  refine seq (auth _ _ _ _ _ _) fun _ => seq (WhirHonestWorkTree.loop _ ?_) fun _ =>
    WhirHonestWorkTree.gate (blank _)
  intro
  unfold WhirMainOpenings.compareAll
  split
  · exact WhirHonestWorkTree.gate (blank _)
  · exact blank _

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkMain
