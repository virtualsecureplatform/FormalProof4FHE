module
public import FormalProof4FHE.HasteBoots.WhirMultiRead
public import FormalProof4FHE.HasteBoots.WhirMultiSender

@[expose] public section
/-! A public two-tag oracle. Every session shares the very same tape.
Both tags remain available to the strategy throughout the interaction. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiInteraction
open InputIndexedOracle MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamEightyPublic (correct)
open WhirMultiRead (Tape online setup)
open WhirMultiObserve (branch)
open WhirMultiGame (Play Wins)
open WhirMultiFeedback (check response)
open scoped Classical
noncomputable section

inductive Strategy where
  | stop
  | query (tag : Bool) (p : Program Input) (next : Input → Strategy)
  | submit (a : Request) (next : Bool → Strategy)

def view (z : Tape) (tag : Bool) := if tag then z.2 else z.1

/-- Specializing to a setup tape never resamples it. The online reduction
can ignore the cost of setup-tag queries, which only increases its budget. -/
def specialize (u : World) : Strategy → Play
  | .stop => .stop
  | .query true p f => .query p fun x => specialize u (f x)
  | .query false p f => specialize u (f (value p u))
  | .submit a f => .submit a fun b => specialize u (f b)

abbrev Budget := ℕ → ℕ → ℕ → Prop
variable (r : Profile) (parse : Input → Option WhirPbsCase.Request)

def succeeds (z : Tape) : Strategy → Budget → Prop
  | .stop, _ => False
  | .query tag p f, B =>
    succeeds z (f (value p (view z tag))) fun q v n => B (cost p (view z tag) + q) v n
  | .submit a f, B =>
    let b := value (check r parse a) z.2
    let k := cost (check r parse a) z.2
    if b = true ∧ ¬ correct a.table then B 0 k 1
    else succeeds z (f b) fun q v n => B q (k+v) (n+1)

theorem measurable (s : Strategy) (B : Budget) :
    MeasurableSet {z | succeeds r parse z s B} := by
  induction s generalizing B with
  | stop => simp [succeeds]
  | query tag p f ih =>
    have h : WhirMultiObserve.Seen (fun z => (value p (view z tag),cost p (view z tag))) := by
      cases tag
      · exact setup p
      · exact online p
    simp only [succeeds]
    exact branch h (fun x z => succeeds r parse z (f x.1)
      (fun q v n => B (x.2 + q) v n)) (fun _ => ih _ _)
  | submit a f ih =>
    simp only [succeeds]
    refine branch (online (check r parse a)) (fun x z =>
      if x.1 = true ∧ ¬ correct a.table then B 0 x.2 1
      else succeeds r parse z (f x.1) (fun q v n => B q (x.2+v) (n+1))) ?_
    intro x
    split
    · by_cases h : B 0 x.2 1 <;> simp [h]
    · exact ih _ _

theorem reduce (z : Tape) (s : Strategy) (B : Budget)
    (hit : succeeds r parse z s B) :
    ∃ q v n, Wins r parse z.2 (specialize z.1 s) q v n ∧ ∃ k ≥ q, B k v n := by
  induction s generalizing B with
  | stop => cases hit
  | query tag p f ih =>
    rw [succeeds] at hit
    obtain ⟨q,v,n,win,k,le,paid⟩ := ih _ _ hit
    cases tag
    · exact ⟨q,v,n,win,_,le.trans (Nat.le_add_left _ _),paid⟩
    · exact ⟨_,v,n,Wins.query win,_,Nat.add_le_add_left le _,paid⟩
  | submit a f ih =>
    rw [succeeds] at hit
    split at hit
    · rename_i h
      exact ⟨_,_,_,Wins.win ((response r parse a z.2).mp h.1) h.2,0,le_rfl,hit⟩
    · rename_i h
      obtain ⟨q,v,n,win,k,le,paid⟩ := ih _ _ hit
      refine ⟨_,_,_,Wins.submit (response r parse a z.2) ?_ win,k,le,paid⟩
      exact fun yes => Classical.byContradiction fun bad => h ⟨yes,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirMultiInteraction
