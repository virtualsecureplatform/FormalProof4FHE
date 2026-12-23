import FormalProof4FHE.LWE.GSWOneCircularCornerSharp
import FormalProof4FHE.LWE.GSWOneCircularCover

/-! # Sharing sampled secret coordinates across a vertex cover of the restored pairs -/

open Matrix OracleComp
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSelfKey GSWSampling Restriction Orbit Prediction

variable {q d h n l : ℕ} [NeZero q] (E : Fin h ⊕ Fin (d-h) ≃ Fin d)
  (I : List (Triangle.Index d))

def Known (i : Fin d) := ∃ j, E (.inr j) = i

def Covers := ∀ u ∈ I, Known E (Half.pair u).1 ∨ Known E (Half.pair u).2

def visible (s : Bits d) : Bits d :=
  join E Bool (fun _ ↦ false, fun i ↦ s (E (.inr i)))

theorem visible_eq (x : Bits h) (b : Bits (d-h)) :
    visible E (join E Bool (x,b)) = join E Bool (fun _ ↦ false,b) := by
  simp [visible, join]

theorem known_eq (s : Bits d) (i : Fin d) (hi : Known E i) :
    visible E s i = s i := by
  obtain ⟨j,rfl⟩ := hi
  simp [visible, join]

def patch (s : Bits d) (w : Tape d) : Tape d :=
  fun u ↦ if u ∈ I then input (visible E s) u else w u

omit [NeZero q] in
theorem patch_eq (hc : Covers E I) (s : Bits d) (w : Tape d) :
    deviation (quarter q d) s (shuffle s (patch E I s w)) =
      deviation (keep q I) s (shuffle s w) := by
  funext u
  by_cases hu : u ∈ I
  · rw [quarter_error]
    rcases hc u hu with ha | hb
    · simp [shuffle, move, patch, hu, input, known_eq E s _ ha, deviation, keep]
    · simp [shuffle, move, patch, hu, input, known_eq E s _ hb, deviation, keep]
  simp [deviation, keep, shuffle, patch, hu]

variable (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) d (errorCount g n p)

def shared (s : Bits d) (X : Raw) : ProbComp Bool := do
  let w ← $ᵗ Tape d
  let v := patch E I s w
  reduce e g p D (X.1 + offset (quarter q d) e g p v,
    X.2 + spread e g p (base (quarter q d) v))

def embedTest := Prefix.padWith E (shared E I e g p D)

theorem embed_real (hc : Covers E I) :
    evalDist (LearningWithErrors.realExperiment (binary h M χ) (embedTest E I e g p D)) =
      evalDist (perturbed (keep q I) e g p χ D) := by
  refine (Prefix.realWith E χ (shared E I e g p D) ?_).trans ?_
  · intro x b
    funext X
    have hw (w : Tape d) : patch E I (join E Bool (x,b)) w =
        patch E I (join E Bool (fun _ ↦ false,b)) w := by
      funext u
      simp only [patch, visible_eq]
    simp only [shared, hw]
  simp only [Pair.instanceDraw, perturbed, shared, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [rotate]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross (shuffle s) (shuffle s).bijective]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  let P := Equiv.addRight (offset (quarter q d) e g p (patch E I s w))
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross P P.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  simp only [P, Equiv.coe_addRight, vecMul_add,
    ← translated (quarter q d) e g p quarter_valid s (patch E I s w), patch_eq E I hc]
  congr 2
  abel

theorem embed_uniform :
    evalDist (LearningWithErrors.randomExperiment (binary h M χ) (embedTest E I e g p D)) =
      evalDist (ideal g n p >>= D) := by
  rw [embedTest, Prefix.uniformWith, ← uniform e g p χ D]
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary d M χ) = ($ᵗ Raw) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits (d-h)) (by simp)]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  unfold shared
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Tape d) (by simp)]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  let v := patch E I (join E Bool (fun _ ↦ false,b)) w
  let P := Equiv.addRight ((offset (quarter q d) e g p v,
    spread e g p (base (quarter q d) v)) : Raw)
  exact evalDist_bind_bijective_uniform_cross P P.bijective (reduce e g p D)

def vertexTest := Project.test E (embedTest E I e g p D)

theorem vertex_cost (hc : Covers E I) :
    (perturbed (keep q I) e g p χ D).boolDistAdvantage (ideal g n p >>= D) =
      2^(d-h) * LearningWithErrors.realAdvantage (binary d M χ) (vertexTest E I e g p D) := by
  rw [vertexTest, ← Project.cost, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (embed_real E I e g p χ D hc),
    probOutput_congr rfl (embed_uniform E I e g p χ D)]

theorem vertex_bound (hc : Covers E I) :
    |advantage g n p χ D - gap (keep q I) e g p χ D| ≤
      2^(d-h) * LearningWithErrors.realAdvantage (binary d M χ) (vertexTest E I e g p D) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) := by
  rw [← vertex_cost E I e g p χ D hc, ← zero_advantage]
  unfold gap advantage ProbComp.boolDistAdvantage
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  rw [abs_sub_comm (Pr[= true | zero g n p χ >>= D]).toReal]
  exact abs_sub_le _ _ _

def incidentList (d h : ℕ) : List (Triangle.Index d) :=
  (List.finRange (d.choose 2)).filter (fun u ↦ decide (h.choose 2 ≤ u.val))

theorem incident_mem (u : Triangle.Index d) :
    u ∈ incidentList d h ↔ u ∈ Cover.exactRows d h := by
  simp [incidentList, Cover.membership]

theorem incident_nodup : (incidentList d h).Nodup :=
  (List.nodup_finRange _).filter _

theorem covered (hh : h ≤ d) : Covers (Prefix.splitAt hh) (incidentList d h) := by
  intro u hu
  simp only [incident_mem, Cover.exactRows, Finset.mem_filter] at hu
  right
  obtain ⟨a,ha⟩ := (Prefix.splitAt hh).surjective (Half.pair u).2
  cases a with
  | inr j => exact ⟨j,ha⟩
  | inl i =>
    have he := congrArg Fin.val ha
    change i.val = _ at he
    exact False.elim (i.isLt.not_ge (he.symm ▸ hu.2 : h ≤ i.val))

theorem incident_size (hh : h ≤ d) :
    (incidentList d h).length = d.choose 2 - h.choose 2 := by
  have he : (incidentList d h).toFinset = Cover.exactRows d h := by
    ext u
    rw [List.mem_toFinset, incident_mem]
  rw [← List.toFinset_card_of_nodup incident_nodup, he, Cover.size hh]

theorem all_pairs (hd : 1 ≤ d) :
    (real g n p χ >>= D).boolDistAdvantage (ideal g n p >>= D) =
      2^(d-1) * LearningWithErrors.realAdvantage (binary d M χ)
        (vertexTest (Prefix.splitAt hd) (incidentList d 1) e g p D) := by
  have hi : ∀ i, i ∈ incidentList d 1 := by
    intro i
    rw [incident_mem, Cover.membership]
    simp
  have hn : (incidentList d 1).Nodup := incident_nodup
  rw [full_cost e g p χ D _ hn hi, ← exact_cost e g p χ D _ hn]
  exact vertex_cost _ _ e g p χ D (covered hd)

end FormalProof4FHE.LWE.GSWOneCircular.Corner
