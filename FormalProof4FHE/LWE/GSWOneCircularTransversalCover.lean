import FormalProof4FHE.LWE.GSWOneCircularTransversalCount

/-! # Large families of supports for a single test -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Transversal
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open PrecisionGates (Positions heavy Avoids reads)
open FreeSet (aux amount)
open IntervalFifteen (bias price restoration)
open IntervalCover (noise)
open OuterLWE (value Close)
open DigitSlice (Observers)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => (k+1)
local notation "m" => amount k
local notation "d" => aux k
local notation "Ks" => Bits (dimension k)
local notation "view" => StoredParity.Circuit.View k
local notation "Posn" => Positions (dimension k) (width k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "B" => PrecisionBudget.limit k
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)
local notation "gadget" => native k
local notation "pub" => publicSamples k
local notation "Law" Z:arg s:arg => IntervalDepth.law k (noise k) Z s

def Many (f : view → Bool) :=
  ∃ (T : Posn) (A : Finset (Finset (Fin (dimension k)))),
    reads gadget pub f T ∧ K^m ≤ A.card ∧ ∀ x ∈ A, x.card = m ∧ Avoids k x T

def Grouped (f : view → Bool) :=
  ∃ (T : Posn) (g : Fin (amount k) × Fin (2*K) ↪ Fin N),
    reads gadget pub f T ∧ 2*(across g (heavy T B)).card ≤ (2*K)^2

theorem grouped (hk : FreeSet.Ready k) {f : view → Bool} (h : Grouped k f) : Many k f := by
  obtain ⟨T,g,ht,he⟩ := h
  let E := heavy T B
  refine ⟨T,usable g E,ht,?_,fun _ hx ↦ allowed g E hx⟩
  have hm : 1 ≤ m := by
    have hh : 0 < FreeSet.rounds k := hk.2.1
    exact (show 0 < 128*(FreeSet.rounds k)^3 by positivity)
  have hx := usable_card g E (by positivity) he
  apply le_of_mul_le_mul_left _ (by decide : 0 < 2)
  refine le_trans ?_ hx
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

theorem pure_bias (hk : FreeSet.Ready k) {f : view → Bool} (h : Many k f) {ε : ℝ}
    (hc : Close k µ (pureD f) d ε) :
    bias k mark (pureD f) ≤ restoration k + price k ε ∧ bias k 0 (pureD f) ≤ price k ε := by
  obtain ⟨T,A,ht,ha,hh⟩ := h
  have hn : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) ha)
  let _ : Nonempty A := hn.to_subtype
  have he (t : Ks) : ProjectionTest.Energy k (fun a : A ↦ FreshSphere.flip t a.val)
      (fun _ ↦ ()) d β :=
    FreeSet.energy k t (fun _ h ↦ (hh _ h).1) ((FreeSet.capacity k hk.2.1).trans ha)
  constructor
  · refine ProjectedBatch.restore k µ he _ hc (fun s ↦ (Law mark s) (pureD f))
      (IntervalFifteen.center k) ?_
    exact fun a ↦ IntervalFifteen.restore k hk.1 _ T (hh _ a.property).2 f ht
  rw [← zero_add (price k ε)]
  refine ProjectedBatch.restore k µ he _ hc (fun s ↦ (Law 0 s) (pureD f)) (fun _ ↦ 0) ?_
  intro a
  simp [IntervalDepth.law,value]

end

end FormalProof4FHE.LWE.GSWOneCircular.Transversal
