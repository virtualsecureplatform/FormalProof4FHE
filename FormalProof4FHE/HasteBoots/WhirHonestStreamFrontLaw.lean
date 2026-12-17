module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontBudget

@[expose] public section
/-! Full statement soundness after bounded preparation, independent of the number of possible headers. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontLaw
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestQueryState (State collectState decode)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptiveWire (select)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNonceScope (Guarded Early)
open WhirHonestWireTrees (Good)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    {X : Type} (p : Program X) (f : X → Roots → Fields u.base.index u.base.k)
    (i : X → Bool)
    (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)

open WhirHonestStreamFront

open WhirHonestStreamFrontPass (pass selectedCase transfer restore)
open WhirHonestStreamFrontBudget (fitsBudget dimensions short)
open WhirHonestStreamSemantic (certified)
open WhirHonestWireIndex (changeFixed room)
open WhirHonestWidePrice (ceiling)

open WhirHonestStreamEightyPrice (Window window)
open WhirHonestWideInstalled (allowance)

def within (mode : Window) (w : World) := cost (front u recipes space aux l p f i) w + u.base.budget ≤ mode.size

private theorem evidence (mode : Window) (hp : Early p) :
    ∃ e : Set World, law e + 1 / 2^105 ≤ mode.risk ∧ ∀ w ∉ e, Good w p →
      within u recipes space aux l p f i mode w → pass u recipes space aux l p f i w → certified (selectedCase u recipes space aux l p f i w) w := by
  by_cases yes : ∃ w, within u recipes space aux l p f i mode w ∧ pass u recipes space aux l p f i w
  · obtain ⟨w,small,ok⟩ := yes
    obtain ⟨left,right,routes,hn,_⟩ := dimensions u recipes space aux l p f i w ok
    let v := changeFixed mode.size u
    let r := room mode.size u recipes space
    obtain ⟨gl,gr⟩ := WhirHonestStreamFrontRoot.groups v recipes r aux l p f i left right w (show mode.size ≤ ceiling by cases mode <;> decide)
      (transfer u recipes space aux l p f i left right mode.size w small ok).2.2
    obtain ⟨e,se,he⟩ := WhirHonestStreamFrontEvidence.certified v recipes r aux l p f i
      left right mode hp u.base.budget routes rfl hn gl gr
    refine ⟨e,se,?_⟩
    intro z out good enough hit
    obtain ⟨len,fit,matched⟩ := transfer u recipes space aux l p f i left right mode.size z enough hit
    exact restore u recipes space aux l p f i left right z ((Nat.le_add_left _ _).trans enough) hit
      (he z out good len fit matched)
  · refine ⟨∅,?_,fun w _ _ small ok => (yes ⟨w,small,ok⟩).elim⟩
    rw [measure_empty,zero_add]
    cases mode with
    | standard => exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 80 ≤ 105)) _
    | wide => exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 78 ≤ 105)) _

theorem certificate (hp : Early p) :
    ∃ e : Set World, law e ≤ 1 / 2^78 ∧ ∀ w ∉ e, Good w p →
      (fitsBudget u l p w ∨ cost p w ≤ 2^42) → pass u recipes space aux l p f i w →
      certified (selectedCase u recipes space aux l p f i w) w := by
  obtain ⟨a,sa,ha⟩ := evidence u recipes space aux l p f i .wide hp
  obtain ⟨b,sb,hb⟩ := short u recipes space aux l p f i
  refine ⟨a ∪ b,(measure_union_le _ _).trans ((add_le_add le_rfl sb).trans sa),?_⟩
  intro w out good small ok
  refine ha w (fun h => out (.inl h)) good (hb w (fun h => out (.inr h)) ?_) ok
  rcases small with fit | le
  · exact fit
  exact (Nat.add_le_add_right (Nat.add_le_add_right le _) _).trans
    (dimensions u recipes space aux l p f i w ok).2.2.2.2

theorem statement (hp : Early p) :
    law {w | Good w p ∧ (fitsBudget u l p w ∨ cost p w ≤ 2^42) ∧
      w ∈ WhirStatement.violation (selectedCase u recipes space aux l p f i w)} ≤ 1 / 2^78 := by
  obtain ⟨e,se,he⟩ := certificate u recipes space aux l p f i hp
  refine (measure_mono ?_).trans se
  rintro w ⟨good,small,a,t,o,hit,no⟩
  by_contra out
  obtain ⟨b,v,r,yes,h⟩ := he w out good small (Option.ne_none_iff_exists'.mpr ⟨_,hit⟩)
  cases Option.some.inj (yes.symm.trans hit)
  exact no h.1

/-- The preparation and collector share all space left over by the primary verifier. -/
theorem standard (hp : Early p) :
    law {w | Good w p ∧ cost p w + allowance u l 8 + u.base.budget ≤ window ∧
      w ∈ WhirStatement.violation (selectedCase u recipes space aux l p f i w)} ≤ 1 / 2^80 := by
  obtain ⟨a,sa,ha⟩ := evidence u recipes space aux l p f i .standard hp
  obtain ⟨b,sb,hb⟩ := WhirHonestStreamFrontBudget.shortAt u recipes space aux l p f i window (by decide)
  refine (measure_mono ?_).trans ((measure_union_le a b).trans ((add_le_add le_rfl sb).trans sa))
  rintro w ⟨good,small,x,t,o,hit,no⟩
  by_contra out
  obtain ⟨y,v,r,yes,h⟩ := ha w (fun h => out (.inl h)) good
    (hb w (fun h => out (.inr h)) small) (Option.ne_none_iff_exists'.mpr ⟨_,hit⟩)
  cases Option.some.inj (yes.symm.trans hit)
  exact no h.1

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontLaw
