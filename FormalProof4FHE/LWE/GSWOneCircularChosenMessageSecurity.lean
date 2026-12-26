import FormalProof4FHE.LWE.GSWOneCircularChosenMessageAdversary

/-! # Correctness, key security and chosen-message security for one generated key -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ChosenMessage

open GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Switch.Slice.Partial.Graph.Gates.Unread (Entries uses)
open DigitSlice (Observers Noises Secure)

open GSWGadget GSWAccumulator GSWMasking GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Clique.Direct.Flip.Original (size size_eq)

abbrev Adversaries := ∀ k, StoredAdversary (native k) (dimension k) (publicSamples k)

def observer (A : Adversaries) : Observers :=
  fun k ↦ challenge (native k) (dimension k) (publicSamples k) (A k)

def Private (χ : Noises) (A : Adversaries) :=
  negligible (fun i ↦ ENNReal.ofReal (bias i (χ i) (A i)))

def Through (χ : Noises) (d : ℕ) :=
  ∀ (P : Polynomial ℕ) (A : Adversaries), P.natDegree ≤ d →
    (∀ i, Efficient i (A i) (P.eval i)) → Private χ A

theorem transfer {χ : Noises} {d : ℕ} (h : PublicCircuit.Through χ d) :
    Through χ d := by
  intro P A hp ha
  have hs : PublicCircuit.Size P prepCost (observer A) :=
    fun i ↦ challenge_size i (A i) (ha i)
  obtain ⟨hc,hr⟩ := h P prepCost (observer A) hp hs
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (bound i (χ i) (A i)))
    (negligible_ofReal_add (negligible_ofReal_add hc hr) loss_small)

theorem ordinary {χ : Noises} {d : ℕ} (h : Through χ d)
    (P Q : Polynomial ℕ) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    {I : ℕ → Type} [∀ k, Fintype (I k)] (coins : ∀ k, ProbComp (I k))
    (M : ∀ k, I k → Bool → StoredParity.Circuit.View k → Bool)
    (D : ∀ k, I k → Single k → Bool)
    (hm : ∀ k i t, Builds (StoredParity.Circuit.wires k) {M k i t} (P.eval k))
    (hd : ∀ k i, Builds (offered k) {D k i} (Q.eval k)) :
    Private χ (fun k ↦ strategy k (coins k) (M k) (D k)) := by
  have h1 : (1 : Polynomial ℕ).natDegree ≤ d := by simp
  have h2 := Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le hp hq) h1
  refine h ((P+Q+1)+(P+Q+1)+1) _ (Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le h2 h2) h1) (fun k ↦ ?_)
  simp only [Polynomial.eval_add,Polynomial.eval_one]
  exact strategy_size k (coins k) (hm k) (hd k)

def Family (χ : Noises) (d : ℕ) :=
  Operational.Reusable χ ∧ Operational.Through χ d ∧ Through χ d

theorem native_family (hl : Hard dimension) : Family fresh 12 := by
  obtain ⟨hc,hs⟩ := Operational.native_family hl
  exact ⟨hc,hs,transfer (PublicCircuit.native_family hl)⟩

theorem cubic_family (hl : Hard cubic) : Family fresh 13 := by
  obtain ⟨hc,hs⟩ := Operational.cubic_family hl
  exact ⟨hc,hs,transfer (PublicCircuit.cubic_family hl)⟩

theorem interval_family (hl : Hard dimension) : Family IntervalCover.noise 14 := by
  obtain ⟨hc,hs⟩ := Operational.interval_family hl
  exact ⟨hc,hs,transfer (PublicCircuit.interval_family hl)⟩

theorem full_iff (hl : Hard dimension) : (∀ d, Family fresh d) ↔ Circular := by
  constructor
  · exact fun h ↦ Operational.all_degrees.mp (fun d ↦ (h d).2.1)
  intro hc d
  exact ⟨Operational.native_correct,Operational.all_degrees.mpr hc d,
    transfer ((PublicCircuit.full_iff hl).mpr hc d)⟩

end FormalProof4FHE.LWE.GSWOneCircular.ChosenMessage
