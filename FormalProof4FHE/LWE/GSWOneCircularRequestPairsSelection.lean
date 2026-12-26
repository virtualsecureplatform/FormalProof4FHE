import FormalProof4FHE.LWE.GSWOneCircularRequestGatesSecurity

/-! # Generate pairs among unread control positions from the addresses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RequestPairs
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open RowRequests
open IntervalCover.Circuit.Gates.Validation (every)
open RequestGates (Gate Addresses Endpoints allFin)

/-! ## Select a fixed pairing from the first unused positions -/

section

variable {X : Type} {S : Signals X} {r b n m t u l : ℕ}
local notation "Idx" => Fin n
local notation "Trace" => Fin t ↪ Fin n
local notation "Pool" => Fin l × Bool ↪ Fin n

def unused (a : Trace) : Finset Idx := (Finset.univ.map a)ᶜ

theorem unused_iff (a : Trace) (j : Idx) :
    j ∈ unused a ↔ ∀ i, ¬a i = j := by
  simp [unused]

theorem unused_card (a : Trace) : (unused a).card = n-t := by
  simp [unused,Finset.card_compl]

def earlier (T : Finset Idx) (j : Idx) := T.filter (· < j)

theorem earlier_card (T : Finset Idx) (h : T.card = m) (i : Fin m) :
    (earlier T (T.orderEmbOfFin h i)).card = i.val := by
  let e := T.orderEmbOfFin h
  have he : earlier T (e i) = (Finset.Iio i).map e.toEmbedding := by
    ext j
    rw [earlier,Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨hj,hl⟩
      have hr : j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      obtain ⟨v,rfl⟩ := hr
      exact ⟨v,Finset.mem_Iio.mpr (e.lt_iff_lt.mp hl),rfl⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨T.orderEmbOfFin_mem h v,e.lt_iff_lt.mpr (Finset.mem_Iio.mp hv)⟩
  rw [he,Finset.card_map,Fin.card_Iio]

theorem location (T : Finset Idx) (h : T.card = m) (i : Fin m) (j : Idx) :
    T.orderEmbOfFin h i = j ↔ j ∈ T ∧ (earlier T j).card = i.val := by
  constructor
  · rintro rfl
    exact ⟨T.orderEmbOfFin_mem h i,earlier_card T h i⟩
  rintro ⟨hj,he⟩
  have hr : j ∈ Set.range (T.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]
    exact hj
  obtain ⟨v,rfl⟩ := hr
  rw [earlier_card] at he
  rw [Fin.ext he]

noncomputable def index (h : t+2*l ≤ n) : Fin l × Bool ↪ Fin (n-t) :=
  (Fintype.equivFinOfCardEq (α := Fin l × Bool) (n := 2*l)
    (by simp [mul_comm])).toEmbedding.trans (Fin.castLEEmb (by omega))

noncomputable def report (h : t+2*l ≤ n) (a : Trace) : Pool :=
  (index h).trans ((unused a).orderEmbOfFin (unused_card a)).toEmbedding

theorem free (h : t+2*l ≤ n) (a : Trace) : Free a (report h a) := by
  rintro i ⟨j,he⟩
  have hm : report h a j ∈ unused a :=
    (unused a).orderEmbOfFin_mem (unused_card a) (index h j)
  exact (unused_iff a _).mp hm i he.symm

theorem report_eq (h : t+2*l ≤ n) (a : Trace) (i : Fin l × Bool) (j : Idx) :
    report h a i = j ↔ j ∈ unused a ∧ (earlier (unused a) j).card = (index h i).val :=
  location _ (unused_card a) (index h i) j

end

/-! ## Test membership and rank among unused positions -/

section

variable {X : Type} {S : Signals X} {r b n m t u l : ℕ}
local notation "Idx" => Fin n
local notation "Trace" => Fin t ↪ Fin n

def freeCost (n r : ℕ) := n*(r+1+1)

theorem free_gate (a : X → Trace) (ht : t ≤ n) (ha : Addresses S a r) (j : Idx) :
    Gate S (fun x ↦ j ∈ unused (a x)) (freeCost n r) := by
  have hh := allFin (fun i x ↦ ¬a x i = j) (fun i ↦ (ha i j).neg)
  exact (hh.budget (Nat.mul_le_mul_right _ ht)).transport (fun x ↦ (unused_iff _ j).symm)

def countCost (n r : ℕ) := NativeAdaptive.counter n (freeCost n r+0+1)

theorem lower_gate (a : X → Trace) (ht : t ≤ n) (ha : Addresses S a r) (j : Idx) (m : ℕ) :
    Gate S (fun x ↦ m ≤ (earlier (unused (a x)) j).card) (countCost n r) := by
  have hh (z : Idx) : Gate S (fun x ↦ z ∈ earlier (unused (a x)) j) (freeCost n r+0+1) :=
    ((free_gate a ht ha z).conj (RequestGates.fixed (z < j))).transport
      (fun _ ↦ by simp [earlier])
  have hg := NativeAdaptive.count_gate (fun x ↦ earlier (unused (a x)) j)
    (fun z ↦ (hh z).out) m
  exact ⟨_,hg,fun _ ↦ by simp⟩

def cost (n r : ℕ) := freeCost n r + (countCost n r+(countCost n r+1)+1)+1

theorem endpoint_gate (a : X → Trace) (h : t+2*l ≤ n) (ha : Addresses S a r) :
    Endpoints S (report h ∘ a) (cost n r) := by
  intro i j
  have ht : t ≤ n := by omega
  have hs := lower_gate a ht ha j
  let v := (index h i).val
  refine ((free_gate a ht ha j).conj ((hs v).conj (hs (v+1)).neg)).transport ?_
  intro x
  rw [Function.comp_apply,report_eq]
  exact and_congr Iff.rfl (show (v ≤ _ ∧ ¬ v+1 ≤ _) ↔ _ = v by omega)

theorem grow {D : X → ProbComp Bool} (hd : Mixture S D r) (h : r ≤ b) :
    Mixture S D b := by
  obtain ⟨I,inst,p,F,hp,ht,hf,he⟩ := hd
  exact ⟨I,inst,p,F,hp,ht,fun i ↦ (hf i).budget h,he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.RequestPairs
