import FormalProof4FHE.LWE.GSWOneCircularFixedBlockDelayed

/-! # Leaving a vanishing fraction of quadratic columns in the interval comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FixedBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index rounds)
open IntervalTriangle (Table signals)

open FirstSample (gap)
open IntervalCover.Circuit.Gates.Decode (budget)

/-! ## A block of ordinary samples and the rest of the triangular table -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def allowance (P : Polynomial ℕ) := size * FirstMask.budget 0 + P

section

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "d" => aux k
local notation "D" => Fin (aux k)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "key" => Bits (aux k)
local notation "Z" => IntervalOrdinary.correction k
local notation "χ" => narrow (FreeSet.index k)
local notation "α" => (2:ZMod (modulus (FreeSet.index k)))^
  (width (FreeSet.index k) - width (FreeSet.index k)/3)
local notation "price" => FirstMask.price (aux k) (Nat.choose (aux k) 2) (width (FreeSet.index k))
variable (U : Finset (Fin (aux k)))

noncomputable def circuit (F : Test) : Test := by
  classical
  exact Classical.choose (forward χ Z U (fun i ↦ FirstMask.translation i b) F)

theorem available (P : Polynomial ℕ) : U.card * price + P.eval k ≤ (allowance P).eval k := by
  rw [allowance,Polynomial.eval_add,Polynomial.eval_mul,size_eq]
  apply Nat.add_le_add_right
  have hu : U.card ≤ d := by simpa using U.card_le_univ
  have hp := FirstMask.bound k 0
  unfold FirstMask.gates at hp
  exact Nat.mul_le_mul (hu.trans (IntervalTriangle.room k)) (by omega)

theorem fitted (P : Polynomial ℕ) (F : Test) (hf : Mixture (signals k) F (P.eval k)) :
    Mixture (signals k) (circuit k U F) ((allowance P).eval k) := by
  have h := (Classical.choose_spec (forward χ Z U (fun i ↦ FirstMask.translation i b) F)).1
  exact budget (h _ hf) (available k U P)

theorem products (s : key) {i j : D} (h : i < j) :
    Z (clear U s) (Triangle.rank i j h) =
      if i ∈ U ∨ j ∈ U then 0 else -(α * binaryEmbed s i * binaryEmbed s j) := by
  rw [IntervalOrdinary.entry]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [hi,hj,binaryEmbed,clear]

theorem clean (s : key) : ∀ c ∈ ordinary U, Z (clear U s) c = 0 := by
  intro c hc
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  rw [products k U s h,ite_eq_left ((incident U h).mp hc)]

theorem first (ho : ∀ i : D, i.val = 0 → i ∈ U) (c : ix) (hc : c.val = 0) :
    c ∈ ordinary U := by
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  change j.val.choose 2 + i.val = 0 at hc
  exact (incident U h).mpr (.inl (ho i (by omega)))

noncomputable def difference (c : ix) (F : Test) :=
  gap (fixed χ Z U) (FirstSample.pulse k c) F

theorem later (c : ix) (F : Test) :
    difference k U c F =
      |Sketch.accept (delayed χ Z U (ordinary U) F) -
        Sketch.accept (delayed χ Z U (ordinary U) (fun X ↦ F (X+(0,FirstSample.pulse k c))))| := by
  rw [difference,gap,fresh χ Z U _ _ (clean k U),fresh χ Z U _ _ (clean k U)]

theorem exact_gap (c : ix) (F : Test) :
    difference k U c (circuit k U F) = FirstPair.gap k c F :=
  (Classical.choose_spec (forward χ Z U (fun i ↦ FirstMask.translation i b) F)).2.2
    (FirstSample.pulse k c)

theorem reverse (P : Polynomial ℕ) (F : Test) (hf : Mixture (signals k) F (P.eval k)) :
    ∃ G : Test, Mixture (signals k) G ((allowance P).eval k) ∧ ∀ c : ix,
      difference k U c F = (2:ℝ)^U.card * FirstPair.gap k c G := by
  obtain ⟨G,hg,_,hv⟩ := backward χ Z U hf
  exact ⟨G,budget hg (available k U P),fun c ↦ hv (FirstSample.pulse k c)⟩

end

end

/-! ## Fixing a public block in the triangular side information -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

abbrev Blocks := ∀ i, Finset (Fin (aux i))
local notation "regular" => OuterLWE.Secure index aux

variable (U : Blocks)

def One := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ F : ViewObserver i,
      Mixture (StoredParity.Circuit.wires i) F (P.eval i) →
        ∀ (e : Fin (aux i) ⊕ Fin (dimension i-aux i) ≃ Fin (dimension i))
          (c : Fin ((aux i).choose 2)), c.val = 0 →
            difference i (U i) c (circuit i (U i) (FirstPair.compiled i e F)) ≤ δ i

def All := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∀ F : Table i → ProbComp Bool, Mixture (signals i) F (P.eval i) →
        ∀ c : Fin ((aux i).choose 2), c.val = 0 → difference i (U i) c F ≤ δ i

theorem one_iff : FirstPair.One ↔ One U := by
  simp only [One,exact_gap,FirstPair.One,FirstPair.Only]

theorem full_iff (hl : regular) : Full ↔ One U :=
  (FirstPair.full_iff hl).trans (one_iff U)

theorem first_pair (ha : All U) : FirstPair.All := by
  intro P
  obtain ⟨δ,hd,ht⟩ := ha (allowance P)
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht] with i hi
  refine ⟨hi.1,fun F hf c hc ↦ ?_⟩
  rw [← exact_gap i (U i)]
  exact hi.2 _ (fitted i (U i) P F hf) c hc

theorem all (hl : regular) (ha : All U) : Full := FirstPair.all hl (first_pair U ha)

theorem all_iff (P : Polynomial ℕ) (hu : ∀ᶠ i in atTop, 2^(U i).card ≤ P.eval i) :
    FirstPair.All ↔ All U := by
  refine ⟨?_,first_pair U⟩
  intro h Q
  obtain ⟨δ,hd,ht⟩ := h (allowance Q)
  refine ⟨_,scaled P hd,?_⟩
  filter_upwards [ht,hu] with i hi hv
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hi.1,fun F hf c hc ↦ ?_⟩
  obtain ⟨G,hg,hz⟩ := reverse i (U i) Q F hf
  rw [hz]
  have he : (2:ℝ)^(U i).card ≤ ((P.eval i:ℕ):ℝ) := by exact_mod_cast hv
  exact mul_le_mul he (hi.2 G hg c hc) (abs_nonneg _) (Nat.cast_nonneg _)

end

/-! ## Leaving only a vanishing fraction of quadratic columns -/

section

open PrecisionBudget (span)

def start (i a : ℕ) : Finset (Fin (aux i)) :=
  Finset.univ.map (Fin.castLEEmb (min_le_right a (aux i)))

theorem card (i a : ℕ) : (start i a).card = min a (aux i) := by
  rw [start,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem initial (i a : ℕ) (h : 0 < a) {x : Fin (aux i)} (hx : x.val = 0) : x ∈ start i a := by
  have h' : 0 < aux i := x.pos
  exact Finset.mem_map.mpr ⟨⟨0,lt_min h h'⟩,Finset.mem_univ _,Fin.ext hx.symm⟩

def logBlock : Blocks := fun i ↦ start i (span i)

theorem logarithmic : FirstPair.All ↔ All logBlock := by
  apply all_iff logBlock (Polynomial.X+1)
  refine Eventually.of_forall fun i ↦ ?_
  rw [logBlock,card,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i))

def left (i : ℕ) := 2*width (index i)

def front : Blocks := fun i ↦ start i (aux i - left i)

theorem counts (i : ℕ) (hr : 1 ≤ rounds i) :
    (remaining (front i)).card = (left i).choose 2 := by
  have hl : left i ≤ aux i := Nat.mul_le_mul_right _ (by omega)
  rw [number,front,card,min_eq_left (Nat.sub_le _ _),Nat.sub_sub_self hl]

theorem count_bound (i : ℕ) (hr : 1 ≤ rounds i) :
    (rounds i)^2 * (remaining (front i)).card ≤ (aux i).choose 2 := by
  have he : aux i = rounds i * left i := by unfold aux left; ring
  rw [counts i hr,he,Nat.choose_two_right,Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ 2)).trans ?_
  rw [sq,mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (by rw [Nat.mul_sub,Nat.mul_one]; omega)

theorem sparse (m : ℕ) :
    ∀ᶠ i in atTop, m * (remaining (front i)).card ≤ (aux i).choose 2 := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (m+1))] with i hi
  change m+1 ≤ rounds i at hi
  exact (Nat.mul_le_mul_right _ (show m ≤ (rounds i)^2 by nlinarith)).trans
    (count_bound i (by omega))

theorem delayed_first :
    ∀ᶠ i in atTop, ∀ c : Fin ((aux i).choose 2), c.val = 0 → c ∈ ordinary (front i) := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 2)] with i hi
  change 2 ≤ rounds i at hi
  have ht : left i < aux i :=
    Nat.mul_lt_mul_of_pos_right (by omega : 2 < 2*rounds i) (by unfold width scale; positivity)
  exact first i (front i) (fun _ hx ↦ initial _ _ (Nat.sub_pos_of_lt ht) hx)

theorem prefix_iff (hl : OuterLWE.Secure index aux) : Full ↔ One front :=
  full_iff front hl

end

end FormalProof4FHE.LWE.GSWOneCircular.FixedBlock
