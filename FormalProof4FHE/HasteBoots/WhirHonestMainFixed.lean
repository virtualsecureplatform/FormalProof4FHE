module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldLink

@[expose] public section
/-! The VEIL parser needs only the end offset. Point uniqueness uses
the fixed destination code and cache independently of the stage reader. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMainFixed
open WhirVeilOffsets (tailEnd back earlier parse Sound cost)
open WhirVeilWire (cap count)
open WhirRowReplay (extension)
open WhirStageReader (Spec)
open WhirSharedSumcheck (gammaTag)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest)

theorem veil {p₀ r₀ : ℕ} (ref : Spec p₀ r₀) :
    ∃ e : Set World, law e ≤ cost q ∧ ∀ w ∉ e, ∀ {p r : ℕ} (spec : Spec p r),
      tailEnd pr spec = tailEnd pr ref → Sound pr spec step start q w := by
  choose bad sz good using fun m : Fin 213 => WhirVeilBatch.sound pr step start q
    (r := 0) Fin.elim0 (fun pre _ => back pr ref m pre)
  refine ⟨⋃ m, bad m,?_,?_⟩
  · refine (measure_iUnion_le bad).trans ((ENNReal.tsum_le_tsum sz).trans ?_)
    simp [tsum_fintype,cost]
  intro w ne p r spec eqPos m fuel otp tail key shift post y quot gamma z draws bytes sub g done ok
  let i : Fin 213 := ⟨count key,Nat.lt_succ_of_le (cap key)⟩
  have h := good i w (fun x => ne (Set.mem_iUnion.mpr ⟨i,x⟩)) _ _ _ done
    Fin.elim0 (fun j => Fin.elim0 j)
  obtain ⟨tl,eq,early⟩ := earlier pr spec m draws bytes
  obtain ⟨_,_,gx,_⟩ := g
  have parsed := parse pr spec m key shift y quot (early.trans sub) tl (extension pr _ gx).1
  have same : back pr ref = back pr spec := by unfold back; rw [eqPos]
  rw [same,parsed,← eq] at h
  exact h ok (WhirVeilWire.distinct key)


open WhirMainInner (Readers schedule)
open WhirProbeUnique (protect Checks)
theorem unique {g : ℕ} (grind : g = 17 ∨ g = 18) (base : Readers S R q) :
    ∃ exc : Set World, law exc ≤ WhirProbeUnique.cost q ∧
      ∀ u ∉ exc, ∀ {p r : ℕ} (spec : Spec p r), Checks step start ctx pr grind base spec u := by
  obtain ⟨e,se,he⟩ := protect step start ctx pr q 1 (schedule pr grind base).second.src
    (by decide) (by decide)
  obtain ⟨f,sf,hf⟩ := protect step start ctx pr q 2 (WhirMainChecks.third pr grind base).src
    (by decide) (by decide)
  obtain ⟨a,sa,ha⟩ := protect step start ctx pr q 3 (schedule pr grind base).last.src
    (by decide) (by decide)
  refine ⟨e ∪ (f ∪ a),(measure_union_le _ _).trans
    (add_le_add se ((measure_union_le _ _).trans (add_le_add sf sa))),?_⟩
  intro u out p r spec
  simp only [Set.mem_union,not_or] at out
  exact ⟨he u out.1,hf u out.2.1,ha u out.2.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestMainFixed
