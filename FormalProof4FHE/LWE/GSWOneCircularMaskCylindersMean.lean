import FormalProof4FHE.LWE.GSWOneCircularMaskCylindersGrid

/-! # Mean conditional changes at ordered product pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCylinders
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
open IntervalDepth (observe)
open SparseSigns (high Bound)
open DisjointHits (Hit)
open GroupGraph (cell)

/-! ## Conditional differences on a public response translation -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "addAt" A:arg => -ActiveProducts.correction k A

noncomputable def difference (D : offer) (A : Rows) (u v : Y) (s : Ks) :=
  if Hit A s then |observe k µ D s (sig s+v+u) - observe k µ D s (sig s+v)| else 0

def Change (D : offer) (A : Rows) (u : Y) (ε : ℝ) :=
  ∀ v, (𝔼 s, difference k D A u v s) ≤ ε

theorem zero (D : offer) (A : Rows) : Change k D A 0 0 := by
  intro v
  simp [difference]

theorem mono {D : offer} {A B : Rows} {u : Y} {ε : ℝ}
    (h : Change k D B u ε) (ha : B ⊆ A) : Change k D A u ε := by
  refine fun v ↦ le_trans (Finset.expect_le_expect fun s _ ↦ ?_) (h v)
  by_cases ht : Hit A s
  · have hb : Hit B s := fun i hi ↦ ht i (ha hi)
    simp only [difference,ite_eq_left ht,ite_eq_left hb,le_refl]
  simp only [difference,ite_eq_right ht]
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem sum {D : offer} {A : Rows} {ε : ℝ} {α : Type} {u : α → Y}
    (T : Finset α) (h : ∀ i ∈ T, Change k D A (u i) ε) :
    Change k D A (∑ i ∈ T, u i) (T.card * ε) := by
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul] using zero k D A
  | @insert i T hi ih =>
    intro v
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,
      one_mul,add_comm (_ * ε)]
    refine le_trans ?_ (add_le_add (h i (Finset.mem_insert_self _ _) (v+∑ j ∈ T, u j))
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) v))
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun s _ ↦ ?_
    simp only [difference,← add_assoc,add_right_comm (sig s+v) (u i)]
    split
    · exact abs_sub_le _ _ _
    · exact le_of_eq (zero_add _).symm

theorem restrict {D : offer} {A : Rows} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Change k D {i,j} (cell k i j) ε) :
    Change k D A (addAt A) ((A.card:ℝ)^2*ε) := by
  rw [← GroupGraph.sum,sq,mul_assoc]
  refine sum k A fun i hi ↦ sum k A fun j hj ↦ ?_
  by_cases hh : i = j
  · subst j
    rw [GroupGraph.diagonal]
    exact fun v ↦ (zero k D A v).trans he
  exact mono k (h i hi j hj hh) (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hi
    rw [Finset.mem_singleton.mp ht]
    exact hj)

end

/-! ## Averaging the differences over the actual binary key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "m" => amount k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "Rows" => Finset (Fin (dimension k))
local notation "sets" => PositiveSet.sets k
local notation "addAt" A:arg => -ActiveProducts.correction k A
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Links" => Finset (Fin (dimension k) × Fin (dimension k))
local notation "allp" => dimension k * (dimension k - 1)

def Allowed (D : offer) (ε : ℝ) :=
  ∃ B : Links, B.card*m^2 ≤ K^10 ∧
    ∀ p : pairs, p.1 ≠ p.2 → p ∉ B → Change k D {p.1,p.2} (cell k p.1 p.2) ε

theorem bound {D : offer} {A : Rows} {ε : ℝ} (h : Change k D A (addAt A) ε) :
    (𝔼 s, if Hit A s then DisjointHits.bias k D s else 0) ≤
      (𝔼 s, high k s (fun _ ↦ true) A 0 D) + ε := by
  refine le_trans ?_ (add_le_add le_rfl (h 0))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold difference
  split
  · rw [DisjointHits.bias,high,SparseSigns.positive,add_zero,add_zero,add_comm,
      abs_sub_comm (observe k µ D s (_ + _))]
    exact abs_sub_le _ _ _
  · exact add_nonneg (abs_nonneg _) le_rfl

theorem locate {D : offer} {ε δ : ℝ} {b : ℕ} (hbnd : Bound k b δ)
    (hd : Mixture wire D b) (he : 0 ≤ ε)
    (hk : FreeSet.Ready k) (hs : 4*m ≤ L) (hm : 1 < m)
    (hc : 2*L^2 ≤ K) (hl : m^2 ≤ L) (h : Allowed k D ε)
    (U : Rows) (hu : U.card ≤ K^2*L) :
    ∃ A : Rows, Disjoint A U ∧ A.card ≤ L ∧
      (𝔼 s, if Hit A s then DisjointHits.bias k D s else 0) ≤ δ + (m:ℝ)^2 * ε := by
  obtain ⟨B,hb,hp⟩ := h
  have hn : 2 ≤ N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hk' : 1 ≤ k := by have := hk.1; omega
  let _ : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  let T := B ∪ CellBalance.blocked k U
  have ht : 2*T.card*m^2 ≤ (allp) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))).trans
      (PairSupply.charge k hk' hc hl hb (CellBalance.count k hk' hu))
  have hx := PairSupply.avoid k hn ht
  have hh : (sets \ PairSupply.bad k T).Nonempty := by
    have hv : 0 < (sets).card := by simpa only [Fintype.card_coe] using (Fintype.card_pos (α := ↥sets))
    exact Finset.card_pos.mp (by omega)
  obtain ⟨A,ha,hg⟩ := DisjointHits.choose k hbnd hd hh
    (PairDirections.half_size k hk hs (by omega) _ Finset.sdiff_subset hx)
    (fun _ _ _ ↦ true)
  have ha' : A.card = m := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp ha).1).2
  have hm' : m ≤ L := hk.2.2
  refine ⟨A,?_,ha'.le.trans hm',?_⟩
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
    refine (bound k (restrict k he ?_)).trans (add_le_add hg le_rfl)
    intro i hi j hj hij
    have hs' := PairSupply.clear k ha ((PairDirections.mem k).mpr ⟨hi,hj,hij⟩)
    exact hp (i,j) hij (fun hh ↦ hs' (Finset.mem_union_left _ hh))

end

/-! ## Stored security from pair differences on average -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "m" => amount k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k) (noise k)

theorem finite {D : offer} {ε δ : ℝ} {b : ℕ} (hbnd : Bound k b δ)
    (hd : Mixture wire D b) (he : 0 ≤ ε)
    (hk : FreeSet.Ready k) (hs : 4*m ≤ L) (hm : 1 < m)
    (hc : 2*L^2 ≤ K) (hl : m^2 ≤ L) (h : Allowed k D ε) :
    adv D ≤ ((K:ℕ):ℝ)^2*(δ+(m:ℝ)^2 * ε) + (1/2:ℝ)^k + IntervalTriangle.baseline k D := by
  have ht := DisjointHits.recode (b := K) (h := L) (Equiv.refl _)
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) (DisjointHits.unit k D)
    (locate k hbnd hd he hk hs hm hc hl h)
  exact (DisjointHits.advantage k D).trans (add_le_add (ht.trans (add_le_add le_rfl
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)))) le_rfl)

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) {ε : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, 0 ≤ ε i ∧ Allowed i (F i) (ε i)) : DigitSlice.Secure noise F := by
  obtain ⟨δ,hd,hu⟩ := SparseSigns.uniform hl P
  have hx : negligible (fun i ↦ ENNReal.ofReal ((amount i:ℝ)^2 * ε i)) := by
    refine negligible_of_eventuallyLE ?_ (scaled (Polynomial.X+1) he)
    filter_upwards [h,PairDirections.squares] with i hi hm
    rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,← Nat.cast_pow]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm.trans (Nat.log_le_self _ _))) hi.1)
  have ht := scaled ((Polynomial.X+1)^2) (negligible_ofReal_add hd hx)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add ht DiscreteGaussianTail.half_pow_negligible)
    (IntervalTriangle.zero_private hl P F hf))
  filter_upwards [h,FreeSet.ready,FreeSet.sparsity 4,
    FreeSet.growing.eventually (eventually_ge_atTop 1),
    PairSupply.room,PairDirections.squares] with i hi hk hs hr hrm hm
  have hp : 1 < amount i := by
    unfold FreeSet.amount
    have hq : 1 ≤ (FreeSet.rounds i)^3 := Nat.one_le_pow _ _ hr
    omega
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_pow]
  exact ENNReal.ofReal_le_ofReal (finite i (hu i) (hf i) hi.1 hk hs hp hrm hm hi.2)

end FormalProof4FHE.LWE.GSWOneCircular.MaskCylinders
