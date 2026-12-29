module
public import FormalProof4FHE.HasteBoots.WhirHonestLayoutPrograms

@[expose] public section
/-! One exceptional event for all layouts and both shared-oracle verifier paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLayoutRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestLayoutCodes
open WhirHonestLayout (Layout)
open WhirHonestParent (Early)
open WhirHonestStreamAdvice
open WhirGoldFour (K)
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open scoped Classical
noncomputable section

section
variable (bad : Layout → Set World)
    (same : ∀ l m, WhirHonestLayoutCodes.code l = WhirHonestLayoutCodes.code m → bad l = bad m)
    {ε : ENNReal} (first : ∀ l, Early l → law (bad l) ≤ ε)
    (both : ∀ l, law (bad l) ≤ ε + ε)

def bucket (p : Code) := {w | ∃ l, WhirHonestLayoutCodes.code l = p ∧ w ∈ bad l}

include same first both

private theorem one (p : Code) :
    law (bucket bad p) ≤ ε + if shared p then ε else 0 := by
  by_cases h : ∃ l, WhirHonestLayoutCodes.code l = p
  · obtain ⟨l,rfl⟩ := h
    have sub : bucket bad (WhirHonestLayoutCodes.code l) ⊆ bad l := by
      rintro w ⟨m,eq,h⟩
      rwa [← same m l eq]
    refine (measure_mono sub).trans ?_
    split
    · exact both l
    · rename_i h
      rw [add_zero]
      exact first l (Classical.byContradiction fun he => h (together l he))
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    rintro w ⟨l,e,_⟩
    exact h ⟨l,e⟩

private theorem cover (ps : List Code) :
    law (⋃ p ∈ ps, bucket bad p) ≤ ((ps.length + (ps.filter shared).length : ℕ) : ENNReal) * ε := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have sub : (⋃ q ∈ p :: ps, bucket bad q) ⊆ bucket bad p ∪ ⋃ q ∈ ps, bucket bad q := by
      intro w h
      obtain ⟨q,hq,hit⟩ := Set.mem_iUnion₂.mp h
      rcases List.mem_cons.mp hq with rfl | mem
      · exact Or.inl hit
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,mem,hit⟩)
    refine (measure_mono sub).trans ?_
    refine (measure_union_le _ _).trans ((add_le_add (one bad same first both p) ih).trans ?_)
    cases h : shared p <;> simp [h] <;> apply le_of_eq <;> ring

theorem union : law {w | ∃ l, w ∈ bad l} ≤ 115 * ε := by
  refine (measure_mono ?_).trans ((cover bad same first both codes).trans ?_)
  · rintro w ⟨l,h⟩
    exact Set.mem_iUnion₂.mpr ⟨_,member l,l,rfl,h⟩
  · rw [counts.1,counts.2]
    norm_num
end

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    (fields : Roots → Fields u.base.index u.base.k)

def violations (a : Advice) := {w | ∃ l, w ∈ statements u recipes space l fields a}

private theorem equivalent (a b : Advice) (eq : a.generator = b.generator) :
    violations u recipes space fields a = violations u recipes space fields b := by
  have h (l : Layout) : statements u recipes space l fields a = statements u recipes space l fields b := by
    obtain ⟨hp,hq⟩ := programs u recipes space l fields a b eq
    unfold statements
    rw [hp,hq]
  simp only [violations,h]

theorem layoutStatement (a : Advice) :
    law (violations u recipes space fields a) ≤ 115 * (1 / 2^78) := by
  apply union (fun l => statements u recipes space l fields a)
  · intro l m eq
    unfold statements
    rw [WhirHonestLayoutPrograms.installed eq,WhirHonestLayoutPrograms.transcript eq]
  · intro l h
    exact WhirHonestStreamEarly.either u recipes space a.aux l fields h
  · intro l
    exact (measure_union_le _ _).trans (add_le_add
      (WhirHonestStreamInstalledLaw.audit u recipes space a.aux l fields)
      (WhirHonestStreamSemantic.statement u recipes space a.aux l fields))

theorem statementAt (x : K) :
    law (failures (violations u recipes space fields) x) ≤ 115 / 2^78 := by
  refine (fixedGenerator _ (equivalent u recipes space fields)
    (layoutStatement u recipes space fields) x).trans ?_
  rw [← mul_div_assoc,mul_one]

theorem statement :
    law {w | ∃ a, w ∈ violations u recipes space fields a} ≤ 115 / 2^62 := by
  refine (adaptive _ (equivalent u recipes space fields)
    (layoutStatement u recipes space fields)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestWideSelection (installed selector)
open WhirHonestSelectedVerifier (wrong_eq)

variable (s : Checked) (f : Roots → Fields s.design.c.index s.design.c.k)

def incorrect (a : Advice) := {w | ∃ l, w ∈ outputs l s f a}

private theorem unchanged (a b : Advice) (eq : a.generator = b.generator) :
    incorrect s f a = incorrect s f b := by
  have h (l : Layout) : outputs l s f a = outputs l s f b := by
    unfold outputs installed selector WhirHonestGateVerifier.guard
    split
    · rename_i ready
      let i := inputs s ready
      obtain ⟨hp,hq⟩ := programs (fixed i) (plans i) (WhirHonestQueryInputs.space i) l f a b eq
      simp only [i] at hp hq
      simp only [hp,hq]
    · rfl
  simp only [incorrect,h]

theorem layoutOutput (a : Advice) : law (incorrect s f a) ≤ 115 * (1 / 2^81) := by
  apply union (fun l => outputs l s f a)
  · intro l m eq
    unfold outputs installed selector WhirHonestGateVerifier.guard
    split
    · rename_i ready
      let i := inputs s ready
      have hp := WhirHonestLayoutPrograms.installed eq (fixed i) (plans i)
        (WhirHonestQueryInputs.space i) a.aux f
      have hq := WhirHonestLayoutPrograms.transcript eq (fixed i) (plans i)
        (WhirHonestQueryInputs.space i) a.aux f
      simp only [i] at hp hq
      simp only [hp,hq]
    · rfl
  · intro l h
    unfold outputs installed selector WhirHonestGateVerifier.guard
    split
    · rename_i ready
      let i := inputs s ready
      rw [← wrong_eq,← wrong_eq]
      exact WhirHonestStreamEarly.outputs (fixed i) (plans i) (WhirHonestQueryInputs.space i)
        a.aux l f h
    · rw [Set.union_self]
      refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
      rintro w ⟨v,hv,_⟩
      exact False.elim ((Option.some_ne_none v) (show (none : Option Fixed) = some v from hv).symm)
  · intro l
    exact (measure_union_le _ _).trans (add_le_add
      (WhirHonestStreamSelection.installedOutput s a.aux l f)
      (WhirHonestStreamSelection.selectorOutput s a.aux l f))

theorem outputAt (x : K) : law (failures (incorrect s f) x) ≤ 115 / 2^81 := by
  refine (fixedGenerator _ (unchanged s f) (layoutOutput s f) x).trans ?_
  rw [← mul_div_assoc,mul_one]

theorem output : law {w | ∃ a, w ∈ incorrect s f a} ≤ 115 / 2^65 := by
  refine (adaptive _ (unchanged s f) (layoutOutput s f)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestLayoutRisk
