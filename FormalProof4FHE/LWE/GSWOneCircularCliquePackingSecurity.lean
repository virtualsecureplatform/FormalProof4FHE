import FormalProof4FHE.LWE.GSWOneCircularCliquePackingBlocks

/-! # Disjoint sets of pairs and simultaneous stored shifts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CliquePacking
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux rounds)
open PrecisionBudget (span)

open SparseClique (few)
open FreeSet (amount)

open NativeXor (Fits)

/-! ## Entropy for a labeled choice of a disjoint block -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "h₀" => StoredStar.radius k
local notation "t₀" => (4*StoredStar.radius k)
local notation "u₀" => (2*StoredStar.radius k)
local notation "r" => rounds k

def Ready := 1 ≤ r ∧ 8*h₀ ≤ K

theorem ready : ∀ᶠ i in atTop, Ready i := by
  filter_upwards [FreeSet.ready,StoredStar.smaller 8,FreeSet.sparsity 1] with i hr hh hs
  exact ⟨hr.2.1,hh.trans ((show amount i ≤ span i by simpa using hs).trans
    (Nat.log_le_self _ _))⟩

theorem radius_ge (hr : Ready k) : 32 ≤ h₀ := by
  have h : 0 < r^2 * (Nat.log 2 r + 1) := by
    have := hr.1
    positivity
  unfold StoredStar.radius
  rw [mul_assoc]
  omega

theorem capacity (hr : Ready k) :
    (2*t₀+1)^d * 2^(2*w) ≤ K^t₀ := by
  have hh := radius_ge k hr
  have hu : (2*t₀+1)^3 ≤ (2*h₀+1)^4 := by
    calc
      _ ≤ (4*(2*h₀+1))^3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by
        rw [mul_pow,pow_succ (2*h₀+1) 3,mul_comm ((2*h₀+1)^3)]
        exact Nat.mul_le_mul_right _ (by omega)
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
  calc
    _ ≤ ((2*h₀+1)^d * 2^(2*w))^4 := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul (2*h₀+1),mul_comm d 3,mul_comm d 4,
        pow_mul,pow_mul (2*h₀+1)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (Nat.pow_le_pow_right (by positivity) (by decide))
    _ ≤ (K^(3*h₀))^4 := Nat.pow_le_pow_left (StoredStar.capacity k hr.1) _
    _ = _ := by rw [← pow_mul,← pow_mul,show 3*h₀*4 = t₀*3 by ring]

theorem fit (hr : Ready k) : K^4 * (4*t₀) ≤ N := by
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,pow_succ K 4,
    ← mul_assoc 2,mul_comm 2 (K^4),mul_assoc (K^4) 2]
  exact Nat.mul_le_mul_left _ (by have := hr.2; omega)

theorem charge (hr : Ready k) :
    (few N u₀).card ≤ K^(11*h₀) := by
  have hu : t₀ ≤ N :=
    le_trans (by omega : t₀ ≤ 4*t₀) ((Nat.le_mul_of_pos_left _ (by positivity)).trans (fit k hr))
  have ht : 16 ≤ K := by have := radius_ge k hr; have := hr.2; omega
  refine (SparseClique.few_le _ (by omega : u₀ ≤ N)).trans ?_
  calc
    _ ≤ N^u₀ * 2^u₀ := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    _ = ((N * 2)^2)^h₀ := by rw [← mul_pow,pow_mul]
    _ ≤ (K^11)^h₀ := by
      apply Nat.pow_le_pow_left
      rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,
        show 2*K^5*2 = 4*K^5 by ring,mul_pow,← pow_mul,
        show 5*2 = 10 by decide,pow_succ K 10,mul_comm (K^10)]
      exact Nat.mul_le_mul_right _ ht
    _ = _ := (pow_mul _ _ _).symm

theorem room (hr : Ready k) {T : Finset Rows} (ht : ∀ A ∈ T, A.card = t₀)
    (hc : (K^4)^t₀ ≤ T.card) {l : ℕ} (hl : l ≤ K^h₀) :
    SparseSigns.Room k T u₀ l := by
  have he : 2*u₀ = t₀ := by ring
  refine ⟨fun A hA ↦ (ht A hA).trans he.symm,?_⟩
  rw [he,mul_assoc]
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (charge k hr) hl) (capacity k hr)) ?_
  rw [← pow_add,← pow_add,show 11*h₀+h₀+t₀ = 4*t₀ by ring,pow_mul]
  exact hc

end

/-! ## All other blocks and a label of the last block may select the reader -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "h₀" => StoredStar.radius k
local notation "u₀" => (2*StoredStar.radius k)
local notation "signing" => Finset (Fin (dimension k)) → Bits (dimension k)
local notation "scoreAt" D:arg z:arg => SecretFilter.translated k D (0,z)

def blockSize := 4 * StoredStar.radius k

noncomputable def scoreGap (D : offer) (v : Y) :=
  scoreAt D v - score fair D

theorem original (D : offer) :
    scoreGap k D 0 = score realView D - score fair D := by
  unfold scoreGap
  exact congrArg (· - score fair D) (SecretFilter.plain k D)

variable {J : Type} [Fintype J] [DecidableEq J] {b : ℕ} {δ : ℝ}
local notation "Packs" => pack (dimension k) (blockSize k) J
local notation "Hs" => J → Finset (Fin (dimension k))

def Fits (u : ℕ) := Ready k ∧ space N (blockSize k) u

theorem supply (hs : Fits k (Fintype.card J)) : (Packs).Nonempty :=
  nonempty hs.2 (fit k hs.1) (by positivity)

theorem labeled (hs : Fits k (Fintype.card J)) (hu : SparseSigns.Bound k b δ)
    {C : Type} [Fintype C] (hc : Fintype.card C ≤ K^h₀)
    (i : J) (a : (Hs) → Ks) (tag : (Hs) → C) (z : (Hs) → C → Y) (F : (Hs) → C → offer)
    (hf : ∀ H l, Mixture wire (F H l) b) :
    (𝔼 H ∈ Packs, |scoreGap k (F (hide i H) (tag H))
      (IntervalOrder.change k (H i) (a H) + z (hide i H) (tag H))|) ≤ δ := by
  refine conditional (supply k hs) i _ fun H hH ↦ ?_
  have hp := options_card hs.2 (fit k hs.1) hH i
  let T := options (blockSize k) H i
  have hr : SparseSigns.Room k T u₀ (Fintype.card C) := by
    refine room k hs.1 ?_ hp hc
    intro A hA
    simpa only [Function.update_self,blockSize] using ((Finset.mem_filter.mp hA).2.1 i)
  have hn : Nonempty T := Finset.nonempty_coe_sort.mpr
    (Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hp))
  have ht := SparseSigns.public_gap k hu hr
    (fun A ↦ a (Function.update H i A)) (fun A ↦ tag (Function.update H i A))
    (z (hide i H)) (F (hide i H)) (hf _)
  simp only [hide,Function.update_idem,Function.update_self]
  exact ht

noncomputable def delta (a : J → (signing)) (H : Hs) (S : Finset J) : Y :=
  ∑ i ∈ S, IntervalOrder.change k (H i) (a i (H i))

omit [Fintype J] in
theorem separate (a : J → (signing)) (H : Hs) {S : Finset J} {i : J} (hi : i ∈ S) :
    delta k a H S = IntervalOrder.change k (H i) (a i (H i)) +
      delta k a (hide i H) (S.erase i) := by
  unfold delta
  conv_lhs => rw [← Finset.add_sum_erase _ _ hi]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [hide,Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem joint (hs : Fits k (Fintype.card J)) (hu : SparseSigns.Bound k b δ)
    (a : J → (signing)) {S : Finset J} (hS : S.Nonempty)
    {D : offer} (hd : Mixture wire D b) (v : Y) :
    (𝔼 H ∈ Packs, |scoreGap k D (delta k a H S + v)|) ≤ δ := by
  obtain ⟨i,hi⟩ := hS
  have h := labeled k hs hu (C := Unit)
    (by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by omega))
    i (fun H ↦ a i (H i)) (fun _ ↦ ())
    (fun H _ ↦ delta k a H (S.erase i) + v) (fun _ _ ↦ D) (fun _ _ ↦ hd)
  simp only [separate k a _ hi,add_assoc]
  exact h

theorem uniform (hl : regular) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i {U : Type} [Fintype U] [DecidableEq U], Fits i (Fintype.card U) →
        ∀ (a : U → Finset (Fin (dimension i)) → Bits (dimension i)) {S : Finset U},
        S.Nonempty → ∀ D : ViewObserver i,
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) → ∀ v : Affine.Body i,
        (𝔼 H ∈ pack (dimension i) (blockSize i) U,
          |scoreGap i D (delta i a H S + v)|) ≤ ε i := by
  obtain ⟨ε,he,hc⟩ := SparseSigns.uniform hl P
  exact ⟨ε,he,fun i _ _ _ hs a _ ht _ hd v ↦ joint i hs (hc i) a ht hd v⟩

theorem available (hr : Ready k) {u : ℕ} (hu : 8*u*(blockSize k)^3 ≤ K^10) : Fits k u := by
  have hh : 8*blockSize k ≤ K^5 := by
    have ht : 4 ≤ K := by have := hr.2; have := radius_ge k hr; omega
    calc
      _ ≤ 4*K := by unfold blockSize; have := hr.2; omega
      _ ≤ K^4*K := Nat.mul_le_mul_right _
        (ht.trans (Nat.le_self_pow (by decide) _))
      _ = _ := by rw [pow_succ K 4]
  refine ⟨hr,?_⟩
  unfold space
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  calc
    _ = 2*(8*u*(blockSize k)^3) + (8*blockSize k)*(2*K^5) := by ring
    _ ≤ 2*K^10 + K^5*(2*K^5) := Nat.add_le_add (Nat.mul_le_mul_left _ hu)
      (Nat.mul_le_mul_right _ hh)
    _ = _ := by ring

end

end FormalProof4FHE.LWE.GSWOneCircular.CliquePacking
