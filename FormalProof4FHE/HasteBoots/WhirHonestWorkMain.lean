module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkTree
public import FormalProof4FHE.HasteBoots.WhirHonestWorkVerifier
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCost

@[expose] public section
/-! A uniform trial bound for the main WHIR verifier independent of the group count. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkMain
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirHonestCompleteRound (series)
open WhirHonestCompleteCharges (charge segment opening last)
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

variable {S R : Type} {q g m p r : ℕ} (ctx pr : Digest) (fuel : ℕ)
    (G : Groups m r) (grind : g = 17 ∨ g = 18) (base : Readers S R q)
    (spec : Spec p r) (msg : Message spec) (data : Wire G)

theorem start (e : WhirMainFold.Edge S R q 19 1 17 106 g) :
    Trials w t (first ctx fuel pr spec msg G data e) (charge fuel 1) := by
  unfold first WhirForkExecution.guard
  split
  · apply combine (m := 0) w t (length w t (segment _ _ _ _ _ _ _))
    intro
    apply zero
    unfold WhirMainChecks.batch
    exact seq (seq (WhirHonestWorkTree.columns _ _ _ _ _) fun _ =>
      seq (WhirHonestNonceScope.draw _ _ _ _) fun _ => WhirHonestWorkTree.gate (blank _))
      fun _ => blank _
  · exact length w t (Entries.pure _ _ _)

def price (f : ℕ) := charge f 1 + (charge f 4 + 16*106 +
  (charge f 4 + 14*59 + (3*(f+3) + (5+13*39))))

theorem total :
    Trials w t (verify ctx fuel pr grind base spec msg G data) (price fuel) := by
  unfold verify price
  apply combine w t (start _ _ _ _ _ _ _ _ _ _)
  intro
  apply combine w t (length w t (opening _ _ _ _ _ _ _ _))
  intro
  apply combine w t (length w t (opening _ _ _ _ _ _ _ _))
  intro
  unfold WhirMainWire.last
  apply combine w t (length w t (series _ _ _ _ _ _ _ _ _))
  intro
  exact length w t (last _ _ _ _ _ _ _ _ _ _)

theorem nine : price 9 ≤ 3300 := by decide

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkMain
