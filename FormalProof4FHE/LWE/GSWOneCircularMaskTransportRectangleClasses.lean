import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectanglePairedFamily
import FormalProof4FHE.LWE.GSWOneCircularSidesMass

/-! # Grouping the surviving amplitudes by three counts -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
open Prediction Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Counts := ℕ × ℕ × ℕ

def classes (m l r t : ℕ) : Finset Counts :=
  Finset.Icc r m ×ˢ Finset.Icc r m ×ˢ Finset.Icc t l

variable {m n d l : ℕ} (e : Fin l ⊕ Fin l ≃ Fin n) (fit : d * (m*m) ≤ n)
local notation "B" => Bits n × Bits n

def counts (w : B) : Counts :=
  ((touched fit true w.1).card,(touched fit false w.2).card,(splitPairs e w).card)

theorem allowed (r t : ℕ) (w : B) :
    counts e fit w ∈ classes m l r t ↔ r ≤ (touched fit true w.1).card ∧
      r ≤ (touched fit false w.2).card ∧ t ≤ (splitPairs e w).card := by
  have hu {u : ℕ} (S : Groups u) : S.card ≤ u := by simpa using Finset.card_le_univ S
  simp [classes,counts,hu]

theorem band (r t : ℕ) (w : B) (hw : counts e fit w ∈ classes m l r t) :
    r ≤ degree w.1 ∧ r ≤ degree w.2 ∧ t ≤ (Shared.disagreement w).card ∧
      t + (Shared.disagreement w).card ≤ n := by
  obtain ⟨ha,hb,hc⟩ := (allowed e fit r t w).mp hw
  exact ⟨ha.trans (degree_bound _ _ _),hb.trans (degree_bound _ _ _),
    hc.trans (both e w).1,(Nat.add_le_add_right hc _).trans (both e w).2⟩

variable {q : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
    (D : Observer g n p) (r t : ℕ)

noncomputable def balance (c : Counts) :=
  ∑ w ∈ Finset.univ.filter (fun w : B ↦ counts e fit w = c), amplitude g p χ D w

theorem grouped (hr : r^2 ≤ m) (ht : d*t^2 ≤ l) :
    surviving e fit g p χ D r t =
      ∑ c ∈ classes m l r t, balance e fit g p χ D c *
        Sides.kernel 1 r m c.2.1 * Sides.kernel 1 r m c.1 * Sides.kernel d t l c.2.2 := by
  have he : Finset.univ.filter (fun w : B ↦ r ≤ (touched fit true w.1).card ∧
      r ≤ (touched fit false w.2).card ∧ t ≤ (splitPairs e w).card) =
      Finset.univ.filter (fun w : B ↦ counts e fit w ∈ classes m l r t) := by
    ext w
    simp [allowed]
  have hm : ∀ w ∈ Finset.univ.filter (fun w : B ↦ counts e fit w ∈ classes m l r t),
      counts e fit w ∈ classes m l r t := fun _ hw ↦ (Finset.mem_filter.mp hw).2
  rw [surviving,he,← Finset.sum_fiberwise_of_maps_to (g := counts e fit) hm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hf : (Finset.univ.filter (fun w : B ↦ counts e fit w ∈ classes m l r t)).filter
      (fun w ↦ counts e fit w = c) = Finset.univ.filter (fun w : B ↦ counts e fit w = c) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ,true_and]
    exact ⟨And.right,fun h ↦ ⟨h.symm ▸ hc,h⟩⟩
  rw [hf,balance,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hu : 1*r^2 ≤ m := by simpa using hr
  rw [← (Finset.mem_filter.mp hw).2,counts,Shared.term,Sides.kernel_eq _ _ hu,
    Sides.kernel_eq _ _ hu,Sides.kernel_eq _ _ ht]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
