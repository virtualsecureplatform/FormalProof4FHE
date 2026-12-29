import FormalProof4FHE.LWE.GSWOneCircularCellBalancePair

/-! # Stored security for observers choosing an endpoint on each orbit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CellBalance
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open SparseSigns (high)
open DisjointHits (Fits)
open GroupGraph (cell)
open PairDirections (used)
open PairDirections (line accept)

/-! ## Accumulating approximate periods on the internal pairs -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "Tr" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "addAt" A:arg => -ActiveProducts.correction k A
local notation "I" => Fin (dimension k)

theorem sum {D : offer} {s : Ks} {ε : ℝ} {α : Type} {z : α → Y} (A : Finset α)
    (h : ∀ i ∈ A, Stable k D s (z i) ε) :
    Stable k D s (∑ i ∈ A, z i) (A.card * ε) := by
  induction A using Finset.induction_on with
  | empty => intro y; simp
  | @insert i A hi ih =>
    intro y
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,
      one_mul,add_comm (_ * ε),add_comm (z i),← add_assoc]
    exact (abs_sub_le _ _ _).trans (add_le_add (h i (Finset.mem_insert_self _ _) _)
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) y))

theorem internal {D : offer} {s : Ks} {ε : ℝ} {A : Rows} (he : 0 ≤ ε)
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Stable k D s (cell k i j) ε) :
    Stable k D s (addAt A) ((A.card:ℝ)^2*ε) := by
  rw [← GroupGraph.sum,sq,mul_assoc]
  refine sum k A fun i hi ↦ sum k A fun j hj ↦ ?_
  by_cases hh : i = j
  · subst j
    rw [GroupGraph.diagonal]
    intro y
    simpa only [add_zero,sub_self,abs_zero] using he
  exact h i hi j hj hh

theorem bounded {D : offer} {s : Ks} {ε : ℝ} {A : Rows} (he : 0 ≤ ε)
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Stable k D s (cell k i j) ε) :
    DisjointHits.bias k D s ≤ high k s (fun _ ↦ true) A 0 D + (A.card:ℝ)^2*ε := by
  have ht := internal k he h (sig s)
  rw [abs_sub_comm] at ht
  rw [DisjointHits.bias,high,SparseSigns.positive,add_zero,add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add ht le_rfl)

theorem zero (u : Y) (i : I) : step k u i 0 = 0 := by
  ext <;> simp [step,line]

def Adaptive (D : offer) (i j : I) (u : Y) :=
  ∀ X : Tr,
    (∀ r t : R, accept k D (X + step k u i r + step k u j t) = accept k D (X + step k u i r)) ∨
    (∀ r t : R, accept k D (X + step k u i r + step k u j t) = accept k D (X + step k u j t))

theorem adaptive {D : offer} {i j : I} {u : Y} (h : Adaptive k D i j u) :
    Balanced k D i j u 0 := by
  apply cross
  intro X t
  rw [add_right_comm X (step k u j t)]
  rcases h X with h|h
  · have hh := h 0 t
    rw [zero,add_zero] at hh
    rw [h,hh,sub_self,abs_zero]
  · have hh := h 1 0
    rw [zero,add_zero,add_zero] at hh
    rw [h,hh,sub_self,sub_self,sub_self,abs_zero]

end

/-! ## Avoiding previously used vertices and all exceptional ordered pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "m" => amount k
local notation "Rows" => Finset (Fin (dimension k))
local notation "sets" => PositiveSet.sets k
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Links" => Finset (Fin (dimension k) × Fin (dimension k))
local notation "allp" => dimension k * (dimension k - 1)

def blocked (U : Rows) : Links := (U ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ U)

theorem count (hk : 1 ≤ k) {U : Rows} (hu : U.card ≤ K^2*L) :
    (blocked k U).card ≤ K^2*L*K^7 := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_product,Finset.card_product,Finset.card_univ,Fintype.card_fin,
    mul_comm N,← Nat.mul_two, mul_assoc,mul_comm N]
  exact Nat.mul_le_mul hu (PairSupply.load k hk)

def Except (D : offer) (ε : ℝ) :=
  ∃ B : Links, B.card*m^2 ≤ K^10 ∧
    ∀ p : pairs, p.1 ≠ p.2 → p ∉ B → Balanced k D p.1 p.2 (cell k p.1 p.2) ε

theorem fits {D : offer} {ε : ℝ} (he : 0 ≤ ε)
    (hk : FreeSet.Ready k) (hs : 4*m ≤ L) (hm : 1 < m)
    (hc : 2*L^2 ≤ K) (hl : m^2 ≤ L) (h : Except k D ε) :
    Fits k D (Equiv.refl _) ((m:ℝ)^2 * ε) := by
  obtain ⟨B,hb,hp⟩ := h
  have hn : 2 ≤ N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hk' : 1 ≤ k := by have := hk.1; omega
  let _ : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  intro U hu
  let T := B ∪ blocked k U
  have ht : 2*T.card*m^2 ≤ (allp) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))).trans
      (PairSupply.charge k hk' hc hl hb (count k hk' hu))
  have hx := PairSupply.avoid k hn ht
  have hh : (sets \ PairSupply.bad k T).Nonempty := by
    have hv : 0 < (sets).card := by simpa only [Fintype.card_coe] using (Fintype.card_pos (α := ↥sets))
    exact Finset.card_pos.mp (by omega)
  refine ⟨_,_,fun _ _ _ ↦ true,hh,PairDirections.half_size k hk hs (by omega) _
    Finset.sdiff_subset hx,fun A ha ↦ ?_⟩
  have ha' : A.card = m := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp ha).1).2
  have hm' : m ≤ L := hk.2.2
  refine ⟨A,?_,ha'.le.trans hm',fun s ht' ↦ ?_⟩
  · refine Finset.disjoint_left.mpr fun i hi hi' ↦ ?_
    have hj' : (A.erase i).Nonempty := by
      rw [← Finset.card_pos,Finset.card_erase_of_mem hi]
      omega
    obtain ⟨j,hj'⟩ := hj'
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj'
    have hn' := PairSupply.clear k ha ((PairDirections.mem k).mpr ⟨hi,hj,hne.symm⟩)
    exact hn' (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_product.mpr ⟨hi',Finset.mem_univ _⟩)))
  · rw [← ha']
    refine bounded k he fun i hi j hj hij ↦ ?_
    have hs' := PairSupply.clear k ha ((PairDirections.mem k).mpr ⟨hi,hj,hij⟩)
    exact step_eq k (hp (i,j) hij (fun hh ↦ hs' (Finset.mem_union_left _ hh)))
      (ht' i hi) (ht' j hj)

end

/-! ## Security from average balance on two mask rows -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "m" => amount k
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Links" => Finset (Fin (dimension k) × Fin (dimension k))

def Local (D : offer) :=
  ∃ B : Links, B.card*m^2 ≤ K^10 ∧
    ∀ p : pairs, p.1 ≠ p.2 → p ∉ B → Adaptive k D p.1 p.2 (cell k p.1 p.2)

theorem local_exact {D : offer} (h : Local k D) : Except k D 0 := by
  obtain ⟨B,hb,hp⟩ := h
  exact ⟨B,hb,fun p hh he ↦ adaptive k (hp p hh he)⟩

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) {ε : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, 0 ≤ ε i ∧ Except i (F i) (ε i)) : DigitSlice.Secure noise F := by
  refine DisjointHits.secure hl P F hf (ε := fun i ↦ (amount i:ℝ)^2 * ε i) ?_ ?_
  · refine negligible_of_eventuallyLE ?_ (scaled (Polynomial.X+1) he)
    filter_upwards [h,PairDirections.squares] with i hi hm
    rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,← Nat.cast_pow]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm.trans (Nat.log_le_self _ _))) hi.1)
  filter_upwards [h,FreeSet.ready,FreeSet.sparsity 4,
    FreeSet.growing.eventually (eventually_ge_atTop 1),
    PairSupply.room,PairDirections.squares] with i hi hk hs hr hu hm
  have ht : 1 < amount i := by
    unfold FreeSet.amount
    have hp : 1 ≤ (FreeSet.rounds i)^3 := Nat.one_le_pow _ _ hr
    omega
  exact ⟨mul_nonneg (sq_nonneg _) hi.1,_,fits i hi.1 hk hs ht hu hm hi.2⟩

theorem choose_endpoint (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Local i (F i)) : DigitSlice.Secure noise F := by
  refine secure hl P F hf (ε := fun _ ↦ 0) ?_ (h.mono fun i hi ↦ ⟨le_rfl,local_exact i hi⟩)
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
      ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
        (∀ᶠ i in atTop, Local i (F i)) → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,choose_endpoint hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.CellBalance
