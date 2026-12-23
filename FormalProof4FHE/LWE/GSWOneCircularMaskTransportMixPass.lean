import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMixTarget

/-! # Existence of short witnesses and a separate solver failure event -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
open Restriction Prediction GSWSelfKey GSWSampling Layer LeftoverHash

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Block.Pool.LayoutAt d n)
local notation "M" => errorCount g n p

abbrev Choices (d p m : ℕ) := Fin m → Fin d → Fin p → Bool

def Accept (L : ℕ) (A : Table q d p) (W : Choices d p M) :=
  ∀ j, Fit.Flat (fun S ↦ phase (source g p) (fun _ ↦ W) A j (bits S) -
    internal e g p (bits S) j) (L / 12)

def empty (L : ℕ) (A : Table q d p) := ¬∃ W, Accept g p e L A W

def gap (C : Solver q d p M) (L : ℕ) (A : Table q d p) :=
  (∃ W, Accept g p e L A W) ∧ ¬Accept g p e L A (C A)

theorem exists_of_rows (L : ℕ) (A : Table q d p)
    (h : ∀ x : Fin M × Fin d, ∃ c, binarySubsetSum A c = target g p e x.1 x.2) :
    ∃ W, Accept g p e L A W := by
  choose c hc using h
  let W := fun j i ↦ c (j,i)
  have he : Exact g p e (fun _ ↦ W) A := fun j i ↦ hc (j,i)
  refine ⟨W,fun j ↦ ?_⟩
  by_cases hd : d = 0
  · exact Or.inl hd
  refine Or.inr ⟨⟨0,by omega⟩,0,fun i k _ _ _ ↦ ?_⟩
  simpa only [Fit.reduced, phase, match_row g p e _ A he, target_phase, sub_self] using
    (Fit.zero_le (q := q) (L / 12))

theorem empty_le (r L : ℕ) :
    Pr[empty g (r+1) e L | ($ᵗ Table q d (r+1))].toReal ≤
      Recycle.cost r (errorCount g n (r+1) * d) ((q^d : ℕ) : ℝ) := by
  have h := all_bound (fun x : Fin (errorCount g n (r+1)) × Fin d ↦
    target g (r+1) e x.1 x.2) r
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card] at h
  refine le_trans ?_ h
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono''
  exact fun A ha he ↦ ha (exists_of_rows g (r+1) e L A he)

theorem risk (C : Solver q d p M) (L : ℕ) :
    Fit.innerRisk g p e (update (source g p) C) L ≤
      Pr[empty g p e L | ($ᵗ Table q d p)].toReal +
      Pr[gap g p e C L | ($ᵗ Table q d p)].toReal := by
  let S := ($ᵗ Table q d p)
  have hu : Pr[fun A ↦ ¬Accept g p e L A (C A) | S] ≤
      Pr[empty g p e L | S] + Pr[gap g p e C L | S] := by
    refine le_trans ?_ (probEvent_or_le _ _ _)
    apply probEvent_mono''
    intro A ha
    by_cases h : ∃ W, Accept g p e L A W
    · exact Or.inr ⟨h,ha⟩
    · exact Or.inl h
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨probEvent_ne_top,probEvent_ne_top⟩) hu
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top] at hb
  refine le_trans ?_ hb
  unfold Fit.innerRisk S
  apply ENNReal.toReal_mono probEvent_ne_top
  rw [← probEvent_congr' (fun _ _ ↦ Iff.rfl) (uniform (d := d) g p), probEvent_map]
  apply probEvent_mono''
  intro A hf ha
  apply hf
  intro j
  unfold Fit.inner
  simp only [clean]
  exact ha j

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
