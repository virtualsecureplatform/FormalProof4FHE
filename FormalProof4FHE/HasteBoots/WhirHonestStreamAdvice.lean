module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEarly
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSelection

@[expose] public section
/-! Uniform soundness over auxiliary configurations chosen after seeing the shared oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamAdvice
open InputIndexedOracle NativeTranscript MeasureTheory Polynomial
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
open WhirFixedAssignment (Fixed compiled)
open NativeRootMessage (Digest)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirHonestQuerySelector (program)
open WhirHonestWindowCalls (pick)
open WhirHonestAdaptivePlan (value)
open scoped Classical
noncomputable section

structure Advice where
  S : Type
  R : Type
  q : ℕ
  g : ℕ
  aux : Auxiliary S R q g

def Advice.generator (a : Advice) := a.aux.first.w

def failures (bad : Advice → Set World) (x : K) :=
  {w | ∃ a, Advice.generator a = x ∧ w ∈ bad a}

variable (bad : Advice → Set World)
    (same : ∀ a b : Advice, a.generator = b.generator → bad a = bad b)
    {ε : ENNReal} (risk : ∀ a, law (bad a) ≤ ε)

include same risk in
theorem fixedGenerator (x : K) : law (failures bad x) ≤ ε := by
  by_cases h : ∃ a : Advice, a.generator = x
  · obtain ⟨a,rfl⟩ := h
    refine (measure_mono ?_).trans (risk a)
    rintro w ⟨b,e,hit⟩
    rwa [← same b a e]
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    rintro w ⟨a,e,_⟩
    exact h ⟨a,e⟩

include same risk in
theorem adaptive : law {w | ∃ a, w ∈ bad a} ≤ 2^16 * ε := by
  let p : K[X] := X ^ (2^16 : ℕ) - C (-1)
  have deg : p.natDegree = 2^16 := natDegree_X_pow_sub_C (-1 : K)
  have nz : p ≠ 0 := fun h => by rw [h,natDegree_zero] at deg; exact (by decide : 0 ≠ (2:ℕ)^16) deg
  have mem (a : Advice) : a.generator ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    simp only [p,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    exact a.aux.first.half
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le p.roots.toFinset
    (failures bad)).trans ?_)
  · rintro w ⟨a,h⟩
    exact Set.mem_iUnion₂.mpr ⟨_,mem a,a,rfl,h⟩
  · refine (Finset.sum_le_sum (fun x _ => fixedGenerator bad same risk x)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' p).trans deg.le)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    (l : Layout) (fields : Roots → Fields u.base.index u.base.k)

theorem programs (a b : Advice) (eq : a.generator = b.generator) :
    pick u recipes space a.aux l fields = pick u recipes space b.aux l fields ∧
    program a.aux l u recipes space fields = program b.aux l u recipes space fields := by
  rcases a with ⟨_,_,_,_,⟨⟨c,_,_,_⟩,_,_,_,_⟩⟩
  rcases b with ⟨_,_,_,_,⟨⟨d,_,_,_⟩,_,_,_,_⟩⟩
  cases c
  cases d
  dsimp only [Advice.generator] at eq
  cases eq
  exact ⟨rfl,rfl⟩

def statements (a : Advice) :=
  {w | w ∈ WhirStatement.violation (compiled (value (pick u recipes space a.aux l fields) w))} ∪
  {w | w ∈ WhirStatement.violation (compiled (value (program a.aux l u recipes space fields) w))}

private theorem invariant (a b : Advice) (h : a.generator = b.generator) :
    statements u recipes space l fields a = statements u recipes space l fields b := by
  obtain ⟨hp,hq⟩ := programs u recipes space l fields a b h
  unfold statements
  rw [hp,hq]

theorem statementAt (x : K) :
    law (failures (statements u recipes space l fields) x) ≤ 1 / 2^77 :=
  fixedGenerator _ (invariant u recipes space l fields)
    (fun a => WhirHonestStreamInstalledLaw.either u recipes space a.aux l fields) x

theorem statement :
    law {w | ∃ a, w ∈ statements u recipes space l fields a} ≤ 1 / 2^61 := by
  refine (adaptive _ (invariant u recipes space l fields)
    (fun a => WhirHonestStreamInstalledLaw.either u recipes space a.aux l fields)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestWideSelection (installed selector)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)

variable (s : Checked) (f : Roots → Fields s.design.c.index s.design.c.k)

def outputs (a : Advice) :=
  event (installed s a.aux l f) incorrect ∪ event (selector s a.aux l f) incorrect

private theorem unchanged (a b : Advice) (h : a.generator = b.generator) :
    outputs l s f a = outputs l s f b := by
  unfold outputs installed selector WhirHonestGateVerifier.guard
  split
  · rename_i ready
    let i := inputs s ready
    obtain ⟨hp,hq⟩ := programs (fixed i) (plans i) (WhirHonestQueryInputs.space i) l f a b h
    simp only [i] at hp hq
    simp only [hp,hq]
  · rfl

theorem outputAt (x : K) : law (failures (outputs l s f) x) ≤ 1 / 2^80 :=
  fixedGenerator _ (unchanged l s f) (fun a => WhirHonestStreamSelection.either s a.aux l f) x

theorem output : law {w | ∃ a, w ∈ outputs l s f a} ≤ 1 / 2^64 := by
  refine (adaptive _ (unchanged l s f)
    (fun a => WhirHonestStreamSelection.either s a.aux l f)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamAdvice
