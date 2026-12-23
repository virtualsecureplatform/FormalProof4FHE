module
public import FormalProof4FHE.TFHE.PBSFeedbackLaw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096

variable (t : Twiddles) (s : Setup stock) (rows : RowLaws stock)
  (initial : Bool) (C : Draw → Cipher)

/-- A local renewal failure somewhere in the chain, even if an earlier gate failed. -/
def broken : (ls : List Link) → History ls.length → Draw → Prop
  | [], _, _ => False
  | l :: ls, h, v => broken ls (Fin.tail h) v ∨
      (¬ lastBad t s initial C ls (Fin.tail h) v ∧ lastBad t s initial C (l :: ls) h v)

theorem cover (ls : List Link) (h : History ls.length) (v : Draw)
    (bad : anyBad t s initial C ls h v) :
    outsideAt Wide.lim (readPhase s (C v)) initial ∨ broken t s initial C ls h v := by
  induction ls with
  | nil => exact Or.inl bad
  | cons l ls ih =>
    rw [anyBad] at bad
    rw [broken]
    by_cases prev : anyBad t s initial C ls (Fin.tail h) v
    · exact (ih _ prev).imp_right Or.inl
    exact Or.inr (Or.inr ⟨fun hx => prev (last_imp t s initial C ls _ _ hx),bad.resolve_left prev⟩)

def edge (l : Link) (ls : List Link) (h : History (l::ls).length) (v : Draw) :=
  ¬ lastBad t s initial C ls (Fin.tail h) v ∧ lastBad t s initial C (l::ls) h v

theorem edge_bound (hk : FitsKey joint s) (l : Link) (ls : List Link) :
    (pathLaw rows (l::ls).length).real {w | edge t s initial C l ls w.1 w.2} ≤ rate := by
  let B (w : History ls.length × Joint) :=
    ¬ lastBad t s initial C ls w.1 w.2.2.1 ∧
    outsideAt Wide.lim (readPhase s (advance t l.gate l.bit s w.2.2.1
      (w.2.1,w.2.2.2) (chain t s C ls w.1 w.2.2.1))) (expected initial (l::ls))
  have hb : ((history rows ls.length).prod (law rows)).real {w | B w} ≤ rate := by
    apply average
    · norm_num [rate]
    intro h
    exact renewal t l.gate l.bit (expected initial ls) s rows hk l.symmetric (chain t s C ls h)
  rw [← (splitLaw rows ls.length).measureReal_eq (p := B)
    ((Set.to_countable _).measurableSet)] at hb
  refine (measureReal_mono ?_).trans hb
  rintro ⟨h,v⟩ ⟨good,fail⟩
  unfold lastBad at fail
  rw [chain] at fail
  exact ⟨good,fail⟩

theorem broken_bound (hk : FitsKey joint s) (ls : List Link) :
    (pathLaw rows ls.length).real {w | broken t s initial C ls w.1 w.2} ≤
      ls.length * rate := by
  induction ls with
  | nil =>
    simp [broken]
  | cons l ls ih =>
    let A (w : History ls.length × Joint) := broken t s initial C ls w.1 w.2.2.1
    let B (w : History ls.length × Joint) :=
      ¬ lastBad t s initial C ls w.1 w.2.2.1 ∧
      outsideAt Wide.lim (readPhase s (advance t l.gate l.bit s w.2.2.1
        (w.2.1,w.2.2.2) (chain t s C ls w.1 w.2.2.1))) (expected initial (l::ls))
    let μ := (history rows ls.length).prod (law rows)
    have ha : μ.real {w | A w} ≤ ls.length * rate := by
      rw [(priorLaw rows ls.length).measureReal_eq
        (p := fun w => broken t s initial C ls w.1 w.2) ((Set.to_countable _).measurableSet)]
      exact ih
    have hb : μ.real {w | B w} ≤ rate := by
      apply average
      · norm_num [rate]
      intro h
      exact renewal t l.gate l.bit (expected initial ls) s rows hk l.symmetric (chain t s C ls h)
    have hu : μ.real {w | A w ∨ B w} ≤ (l::ls).length * rate :=
      (measureReal_union_le _ _).trans ((add_le_add ha hb).trans (by
        rw [List.length_cons,Nat.cast_succ]; exact le_of_eq (by ring)))
    rw [← (splitLaw rows ls.length).measureReal_eq (p := fun w => A w ∨ B w)
      ((Set.to_countable _).measurableSet)] at hu
    refine (measureReal_mono ?_).trans hu
    rintro ⟨h,v⟩ bad
    change broken t s initial C (l::ls) h v at bad
    rw [broken] at bad
    rcases bad with prev | ⟨good,fail⟩
    · exact Or.inl prev
    unfold lastBad at fail
    rw [chain] at fail
    exact Or.inr ⟨good,fail⟩
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
