module
public import FormalProof4FHE.TFHE.PBSFringeWideTable
public import FormalProof4FHE.TFHE.PBSFringeBound
public import FormalProof4FHE.TFHE.PBSScreenCover
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure

/-!
# Certified Stage 3 program verifier (`Circuit.FringeWide`) and cone-covering corollary

1. `whole`, `passes`, `checkProgram`, `verify`, `Passed`, `certified`, `preserved`,
   `at_radius`, `gate82`, `gate84`, `gate85`, `gate86`.
2. Standalone multi-cone corollary `cone_cover_per77`: certifies arbitrary-size DAGs `os`
   at `≤ os.length / 2^40` for `42 ≤ d ≤ 77` whenever each gate's covered ancestor cone has
   `≤ 2,941` distinct gates (reusing `Circuit.Screen.cone_split`).
-/

def whole (d m B : ℕ) : Bool :=
  decide (42 ≤ d ∧ d ≤ (Compensated.request d).1 ∧ 55 ≤ (Compensated.request d).1 ∧ m ≤ 3025) &&
    decide (costWide (Compensated.request d).2 m ≤ Verifier.charge B)

def passes (n d B : ℕ) (os : List Op) : Bool :=
  whole d os.length B || Fringe.passes n d B os ||
    whole d (Cone.distinct n os).length B

def checkProgram (N d B : ℕ) (g : List Op) : Bool :=
  ((decide (0 < N) && Inspect.legal N g) && passes (N - 1) d B (Inspect.program N g)) ||
    Fringe.checkProgram N d B g

section SoundWide
variable {n d : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem whole_sound {m B : ℕ} (os : List Op)
    (hg : (Cone.distinct n os).length ≤ m) (h : whole d m B) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B : ℝ) / 2 ^ 40 := by
  simp only [whole, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hr, hd, hm⟩, hb⟩ := h
  have hq : (Verifier.charge B : ℝ) = (B : ℝ) / 2 ^ 40 := by unfold Verifier.charge; push_cast; rfl
  exact (measureReal_mono (Margin.shrink bits t hl hr os)).trans
    ((distinctWide bits t rows os _ hd hg hm).trans ((Rat.cast_le.mpr hb).trans hq.le))

theorem passes_sound {B : ℕ} (os : List Op) (h : passes n d B os) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B : ℝ) / 2 ^ 40 := by
  simp only [passes, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact whole_sound bits rows t os (Chronology.size n os) h
  · exact Fringe.passes_sound bits rows t os h
  · exact whole_sound bits rows t os le_rfl h

theorem verify (B : ℕ) (g : List Op) (h : checkProgram (n + 1) d B g = true) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Program.failure bits t d g)) ≤ (B : ℝ) / 2 ^ 40 := by
  rw [checkProgram, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Inspect.valid, Inspect.equivalent] at h
  rcases h with ⟨hv, hp⟩ | hold
  · refine (measureReal_mono ?_).trans (passes_sound bits rows t (Program.program (n + 1) g) hp)
    exact fun v hv' => (Program.equivalent bits t g hv.2 v).mp hv'
  · exact Fringe.verify bits rows t B g hold

structure Passed (N d B : ℕ) (g : List Op) : Prop where
  checked : checkProgram N d B g = true

theorem certified (B : ℕ) (g : List Op) (h : Passed (n + 1) d B g) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Program.failure bits t d g)) ≤ (B : ℝ) / 2 ^ 40 :=
  verify bits rows t B g h.checked

end SoundWide

theorem preserved {N d B : ℕ} (g : List Op) (h : Fringe.checkProgram N d B g = true) :
    checkProgram N d B g = true := by
  simp only [checkProgram, Bool.or_eq_true]
  exact Or.inr h

theorem at_radius {n d m : ℕ} (g : List Op) (hv : Program.valid (n + 1) g)
    (h : g.length ≤ m) (hc : 42 ≤ d ∧ d ≤ (Compensated.request d).1 ∧
       55 ≤ (Compensated.request d).1 ∧ m ≤ 3025)
    (hs : eachWide (Compensated.request d).2 m ≤ 1 / 2 ^ 40) :
    checkProgram (n + 1) d g.length g = true := by
  rw [checkProgram, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Inspect.valid,
    Inspect.equivalent]
  refine Or.inl ⟨⟨decide_eq_true (by omega), hv⟩, ?_⟩
  simp only [passes, Bool.or_eq_true, Program.length_program]
  refine Or.inl (Or.inl ?_)
  rw [whole, Bool.and_eq_true, costWide]
  exact ⟨decide_eq_true ⟨hc.1, hc.2.1, hc.2.2.1, h.trans hc.2.2.2⟩,
    decide_eq_true (Inspect.enough _ _ ((price_monoWide _ h (by omega)).trans hs) le_rfl)⟩

theorem gate82 {n : ℕ} (g : List Op) (hv : Program.valid (n + 1) g)
    (h : g.length ≤ 3000) : checkProgram (n + 1) 82 g.length g = true :=
  at_radius g hv h (by decide) (by decide +kernel)

theorem gate84 {n : ℕ} (g : List Op) (hv : Program.valid (n + 1) g)
    (h : g.length ≤ 3000) : checkProgram (n + 1) 84 g.length g = true :=
  at_radius g hv h (by decide) (by decide +kernel)

theorem gate85 {n : ℕ} (g : List Op) (hv : Program.valid (n + 1) g)
    (h : g.length ≤ 2997) : checkProgram (n + 1) 85 g.length g = true :=
  at_radius g hv h (by decide) (by decide +kernel)

theorem gate86 {n : ℕ} (g : List Op) (hv : Program.valid (n + 1) g)
    (h : g.length ≤ 2985) : checkProgram (n + 1) 86 g.length g = true :=
  at_radius g hv h (by decide) (by decide +kernel)

/-! ## Standalone multi-cone covering corollary (`≤ G / 2^40` for `42 ≤ d ≤ 77`) -/

def singleWide77 (os : List Op) : Bool :=
  decide (os.length ≤ 2941)

def coversWide (n : ℕ) (os : List Op) : Bool :=
  singleWide77 os || singleWide77 (Cone.distinct n os)

def paidWide (n : ℕ) (os : List Op) (o : Op) : Bool :=
  coversWide n (o :: os) || coversWide n (Cone.schedule n os o)

def allPaidWide (n : ℕ) : List Op → Bool
  | [] => true
  | o :: os => paidWide n os o && allPaidWide n os

section ConeCoverWide
variable {n d : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "F" => fun b => Measure.real (stockLaw rows (n + 1)) (Set.ofPred (Tilt.failure bits t d b))

theorem one_wide (hd : 42 ≤ d) (hu : d ≤ 77) (os : List Op) (h : singleWide77 os = true) :
    (F) os ≤ 1 / 2 ^ 40 := by
  simp only [singleWide77, decide_eq_true_eq] at h
  exact joint bits t rows os hd hu ((Chronology.size n os).trans h)

theorem covered_wide (hd : 42 ≤ d) (hu : d ≤ 77) (os : List Op) (h : coversWide n os = true) :
    (F) os ≤ 1 / 2 ^ 40 := by
  rcases Bool.or_eq_true_iff.mp h with ha | hb
  · exact one_wide bits rows t hd hu os ha
  · exact (measureReal_mono (Profile.compact bits t hd os)).trans
      (one_wide bits rows t hd hu _ hb)

theorem charge_wide (hd : 42 ≤ d) (hu : d ≤ 77) (os : List Op) (o : Op)
    (hp : paidWide n os o = true) :
    (F) (o :: os) ≤ (F) os + 1 / 2 ^ 40 := by
  rcases Bool.or_eq_true_iff.mp hp with h | h
  · exact (covered_wide bits rows t hd hu _ h).trans (le_add_of_nonneg_left measureReal_nonneg)
  · exact (measureReal_mono (show Set.ofPred (Tilt.failure bits t d (o :: os)) ⊆
      Set.ofPred (Tilt.failure bits t d os) ∪
        Set.ofPred (Tilt.failure bits t d (Cone.schedule n os o)) from
          Screen.cone_split t d bits os o)).trans
            ((measureReal_union_le _ _).trans (add_le_add le_rfl (covered_wide bits rows t hd hu _ h)))

/-- Arbitrary-size multi-cone certification for `42 ≤ d ≤ 77`: whenever every gate's
ancestor cone (after sharing identical requests) has `≤ 2,941` distinct gates,
the entire circuit of arbitrary size `os.length` fails with probability `≤ os.length / 2^40`. -/
theorem cone_cover_per77 (hd : 42 ≤ d) (hu : d ≤ 77) (os : List Op)
    (h : allPaidWide n os = true) :
    (F) os ≤ os.length * (1 / 2 ^ 40) := by
  induction os with
  | nil =>
    simp only [Rooted.base bits t d rows, List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons o ps ih =>
    simp only [allPaidWide, Bool.and_eq_true] at h
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (charge_wide bits rows t hd hu ps o h.1).trans (add_le_add (ih h.2) le_rfl)

end ConeCoverWide

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
