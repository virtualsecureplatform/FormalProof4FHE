import FormalProof4FHE.LWE.GSWOneCircularFirstPairTransport

/-! # Equivalent test on the first response of the short table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstPair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open FreeSet (aux rounds)

open NativeShift (shifted_gates)
open IntervalTriangle (Table signals)

/-! ## The first entry can supply any pair of original coordinates -/

section
variable (k : ℕ)
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "E" => IntervalTriangle.split k
local notation "I" => Fin (dimension k)
local notation "D" => Fin (aux k)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "E₀" => Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k)
variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "ε₀" => IntervalTriangle.cost k
local notation "ε₁" => IntervalBits.loss k (width (FreeSet.index k)/3)

theorem send {U V : Type} [DecidableEq V] (f : U ≃ V) {x y : U} (hx : x ≠ y)
    {z t : V} (hz : z ≠ t) : ∃ e' : U ≃ V, e' x = z ∧ e' y = t := by
  let f' := f.trans (Equiv.swap (f x) z)
  have he : f' x = z := Equiv.swap_apply_left _ _
  have hy : z ≠ f' y := by rw [← he]; exact f'.injective.ne hx
  refine ⟨f'.trans (Equiv.swap (f' y) t),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hy hz]

theorem place (hr : 1 ≤ rounds k) {x y : I} (hx : x < y) :
    ∃ (e' : E₀) (i j : D) (hij : i < j), e' (.inl i) = x ∧ e' (.inl j) = y ∧
      (Triangle.rank i j hij).val = 0 := by
  have hd : 2 ≤ d := by
    unfold FreeSet.aux
    exact le_trans (by omega : 2 ≤ 2 * rounds k)
      (Nat.le_mul_of_pos_right _ (by unfold width scale; positivity))
  let x₀ : D := ⟨0,by omega⟩
  let x₁ : D := ⟨1,by omega⟩
  have h₀ : x₀ < x₁ := by change (0:ℕ) < 1; decide
  obtain ⟨e',he,hf⟩ := send E (fun hh ↦ h₀.ne (Sum.inl.inj hh)) hx.ne
  exact ⟨e',x₀,x₁,h₀,he,hf,rfl⟩

def Only (F : offer) (δ : ℝ) :=
  ∀ (e' : E₀) (c : ix), c.val = 0 → gap k c (compiled k e' F) ≤ δ

theorem from_first (he : B ≤ v) (hr : 1 ≤ rounds k) {F : offer} {δ : ℝ} (ht : Only k F δ) :
    PairedShift.Single k F (δ + (ε₀ + ε₀ + ε₁)) := by
  intro x y hx
  obtain ⟨e',i,j,hij,rfl,rfl,hc⟩ := place k hr hx
  exact (pulse_bound k e' he F hij hx).trans (add_le_add (ht e' _ hc) le_rfl)

end

/-! ## Hiding a single public change in the first short response -/

section
variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k
local notation "w" => width (FreeSet.index k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "p" => modulus (FreeSet.index k)
local notation "r" => width (FreeSet.index k) / 3
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "small" => batch (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
  (width (FreeSet.index k))
local notation "regular" => OuterLWE.Secure FreeSet.index aux

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "ε₀" => IntervalTriangle.cost k
local notation "ε₁" => IntervalBits.loss k (width (FreeSet.index k)/3)

theorem cost_nn : 0 ≤ ε₀ := by
  unfold IntervalTriangle.cost NativeTriangle.realCost Reduction.loss Recycle.cost
  positivity

theorem lift_fee : 0 ≤ ε₀ + ε₀ + ε₁ :=
  add_nonneg (add_nonneg (cost_nn k) (cost_nn k)) (by unfold IntervalBits.loss Reduction.loss; positivity)

theorem efficient (P : Polynomial ℕ) (F : offer) (hf : Mixture S F (P.eval k)) :
    Mixture small (compiled k e F) ((NativeTriangle.budget P).eval k) := by
  obtain ⟨hr,hs,hw⟩ := IntervalTriangle.widths k
  obtain ⟨U,hU,z,f,hz,ht,hf',he⟩ := NativeTriangle.randomized e g pub a
    (show q = 2^W by unfold modulus; rfl) (show p = 2^w by unfold modulus; rfl)
    (show v = 2^r from rfl) rfl rfl (IntervalTriangle.lift k) (IntervalTriangle.large_split k)
    (hr.trans hs) hw µ (IntervalTriangle.exterior k e P F hf)
  exact ⟨U,hU,z,f,hz,ht,fun i ↦ (hf' i).budget (IntervalTriangle.gate_bound k P),he⟩

end

def One := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∀ F : ViewObserver i, Mixture (StoredParity.Circuit.wires i) F (P.eval i) → Only i F (δ i)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem necessary (hl : regular) (hs : Full) : One := by
  have hu := SecretFilter.uniform_real hl hs
  intro P
  obtain ⟨ε,he,ht⟩ := hu P
  obtain ⟨γ,hg,hv⟩ := hu (queryPoly P)
  have hh := IntervalTriangle.small_cost
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hh hh)
    (negligible_ofReal_add he hg),?_⟩
  filter_upwards [IntervalTriangle.enough] with k hk
  refine ⟨add_nonneg (add_nonneg (cost_nn k) (cost_nn k)) (add_nonneg (ht k).1 (hv k).1),?_⟩
  intro F hf e c _
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
  exact (sub_le_iff_le_add.mp (abs_le.mp (compare k e hk F hij)).2).trans
    (add_le_add le_rfl ((SecretFilter.triangle k F _).trans
      (add_le_add ((ht k).2 F hf) ((hv k).2 _ (shifted_gates k P F hf _)))))

theorem sufficient (hl : regular) (hs : One) : Full := by
  apply PairedShift.sufficient hl
  intro P
  obtain ⟨δ,hd,ht⟩ := hs P
  have hh := IntervalTriangle.small_cost
  refine ⟨_,negligible_ofReal_add hd
    (negligible_ofReal_add (negligible_ofReal_add hh hh) IntervalTriangle.rounding),?_⟩
  filter_upwards [ht,FreeSet.ready,IntervalTriangle.enough] with k hh hr he
  exact ⟨add_nonneg hh.1 (lift_fee k),
    fun F hf ↦ from_first k he hr.2.1 (hh.2 F hf)⟩

theorem full_iff (hl : regular) : Full ↔ One := ⟨necessary hl,sufficient hl⟩

def All := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∀ F : Table i → ProbComp Bool, Mixture (signals i) F (P.eval i) →
        ∀ c : Fin ((aux i).choose 2), c.val = 0 → gap i c F ≤ δ i

theorem all (hl : regular) (hs : All) : Full := by
  apply sufficient hl
  intro P
  obtain ⟨δ,hd,ht⟩ := hs (NativeTriangle.budget P)
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht] with k hk
  exact ⟨hk.1,fun F hf e c hc ↦ hk.2 _ (efficient k e P F hf) c hc⟩

end FormalProof4FHE.LWE.GSWOneCircular.FirstPair
