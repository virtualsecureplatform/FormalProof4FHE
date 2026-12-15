module
public import FormalProof4FHE.HasteBoots.WhirDegreeWitness

@[expose] public section
/-! Characterize the exact sets of alternatives attainable by arbitrary
selectors. Even selectors with a single input and a three-command
completion bound suffice to realize every such set. -/
namespace FormalProof4FHE.HasteBoots.WhirSharpDegree
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case record)
open WhirLifetimeSearch (output prefixAt)
open WhirInputDegree (within conflict limit maximum)
open WhirDegreeWitness (State step actual)
open WhirPreludeCases (logs)
open WhirSwitchWork (extra reads)
open WhirMerkleCache (keys)
open WhirCompactSelection (charge)
open OracleMachine (Command)
open scoped Classical
noncomputable section

theorem realizes (s : Finset Case) (x : Input) (v : World)
    (h : ∀ c ∈ s, conflict x v c) :
    extra (step s x v) .initial 2 (actual s x v) x = s := by
  apply Finset.Subset.antisymm
  · exact WhirInputDegree.inside _ _ (WhirDegreeWitness.legal s x v) _ _ _
  · intro c m
    exact WhirDegreeWitness.attained s x v ⟨c,m⟩ (h c m)

variable (domain : Set Case) (P : Finset Case → Prop)

def uniform :=
  ∀ (S : Type) (select : S → Command S Case) (init : S), within select init domain →
    ∀ q, ∀ l ∈ logs (record (prefixAt select init q)), ∀ x ∈ keys l,
      P (extra select init q l x)

def short :=
  ∀ (S : Type) (select : S → Command S Case) (init : S), within select init domain →
    (∀ w, reads select init w ≤ 1) → (∀ w, ∃ c, output select init 3 w = .inr c) →
    ∀ l ∈ logs (record (prefixAt select init 2)), ∀ x ∈ keys l,
      P (extra select init 2 l x)

def feasible :=
  ∀ s : Finset Case, ↑s ⊆ domain → ∀ x v, (∀ c ∈ s, conflict x v c) → P s

theorem sufficient (h : feasible domain P) : uniform domain P := by
  intro S select init ok q l _ x _
  exact h _ (WhirInputDegree.inside select init ok q l x) x (WhirPreludeCases.tape l)
    fun _ m => WhirInputDegree.necessary select init m

theorem restrict (h : uniform domain P) : short domain P :=
  fun S select init ok _ _ => h S select init ok 2

theorem necessary (empty : P ∅) (h : short domain P) : feasible domain P := by
  intro s hs x v all
  rcases s.eq_empty_or_nonempty with eq|ne
  · exact eq.symm ▸ empty
  have ok : within (step s x v) .initial domain :=
    fun q c m => hs (WhirDegreeWitness.legal s x v q c m)
  have done : ∀ w, ∃ c, output (step s x v) .initial 3 w = .inr c := by
    intro w
    obtain ⟨c,_,out⟩ := WhirDegreeWitness.finishes s x v ne w
    exact ⟨c,out⟩
  have result := h _ (step s x v) .initial ok (WhirDegreeWitness.reads s x v) done _
    (WhirDegreeWitness.logged s x v) x (by rw [WhirDegreeWitness.actual_keys]; simp)
  rwa [realizes s x v all] at result

theorem exact_limit (d : ℕ) :
    uniform domain (fun t => t.card ≤ d) ↔ limit domain d :=
  ⟨fun h => necessary domain _ (Nat.zero_le d) (restrict domain _ h),sufficient domain _⟩

theorem short_limit (d : ℕ) :
    short domain (fun t => t.card ≤ d) ↔ limit domain d :=
  ⟨necessary domain _ (Nat.zero_le d),fun h => restrict domain _ (sufficient domain _ h)⟩

theorem exact_fee (d : ℕ) :
    uniform domain (fun t => ∑ c ∈ t, charge c ≤ d) ↔
      feasible domain (fun t => ∑ c ∈ t, charge c ≤ d) :=
  ⟨fun h => necessary domain _ (by simp) (restrict domain _ h),sufficient domain _⟩

/-- No user-supplied switching degree for a finite set of allowed cases. -/
theorem optimal (s : Finset Case) (d : ℕ) :
    uniform ↑s (fun t => t.card ≤ d) ↔ maximum s ≤ d :=
  (exact_limit _ _).trans (WhirInputDegree.computed _ _)

theorem compact {S : Type} (select : S → Command S Case) (init : S) (s : Finset Case)
    (ok : within select init ↑s) (pow18 : Bool)
    (size : ∀ c ∈ s, WhirCompactSelection.small c ∧ c.pow18 = pow18)
    (budget : (∫⁻ w, reads select init w ∂law) * maximum s ≤ if pow18 then 17 else 10) :
    law (WhirForcedLifetime.uncertified select init) ≤ 1 / 2^80 :=
  WhirInputDegree.compact select init ok ((WhirInputDegree.computed s _).mpr le_rfl)
    pow18 size budget

end
end FormalProof4FHE.HasteBoots.WhirSharpDegree
