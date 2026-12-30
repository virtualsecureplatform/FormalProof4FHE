import FormalProof4FHE.LWE.GSWOneCircularPublicRefreshState

/-! # A public same-weight refresh criterion for fresh stored GSW -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PublicRefresh
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux rounds)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (Cost)
open ExactFamily (limit)

open RefreshStep (rounded prepare step)

/-! ## Circuit composition for one recoding step -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "step₀" => 2^(width (FreeSet.index k)-3)

theorem identity : BatchSize W w (fun X : Tr ↦ X) 0 := input

theorem read_cost (c : Col) : Cost k (row k c) 0 :=
  ⟨fun i ↦ (identity k).mask i c,(identity k).body c⟩

theorem supply (c : Col) {Y : Map} {u : ℕ} (hy : Cost k Y u) :
    BatchSize W w (fun X ↦ put k c X (Y X)) u := by
  constructor
  · intro i j
    by_cases h : j = c
    · simpa only [put,of_apply,h,↓reduceIte] using! hy.1 i
    simpa only [put,of_apply,h,↓reduceIte] using!
      ((identity k).mask i j).budget (Nat.zero_le u)
  intro j
  by_cases h : j = c
  · simpa only [put,h,↓reduceIte] using! hy.2
  simpa only [put,h,↓reduceIte] using! ((identity k).body j).budget (Nat.zero_le u)

theorem word {G : Tr → Tr} {u r : ℕ} (hg : Builds W (pull G W) u) {f : Tr → R}
    (hf : Has W w f r) : Has W w (fun X ↦ f (G X)) (u+r) := by
  have ht := hg.series (hf.subst G)
  simpa only [Has,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def] using! ht

theorem compose {G : Tr → Tr} {u r : ℕ} (hg : Builds W (pull G W) u) {F : Map}
    (hf : Cost k F r) : Cost k (fun X ↦ F (G X)) (u+r) :=
  ⟨fun i ↦ word k hg (hf.1 i),word k hg hf.2⟩

theorem reduce (c : Col) : Cost k (fun X ↦ rounded (row k c X)) 0 := by
  have hp : p = 2^w := by unfold modulus; rfl
  exact ⟨fun i ↦ NativeHalf.half_has hp ((read_cost k c).1 i),
    NativeHalf.half_has hp (read_cost k c).2⟩

theorem feed (c : Col) :
    Cost k (fun X ↦ prepare step₀ (row k c X)) (adder w) := by
  have hp : p = 2^w := by unfold modulus; rfl
  refine ⟨fun i ↦ ((reduce k c).1 i).budget (Nat.zero_le _),?_⟩
  simpa only [RefreshStep.prepare,sub_eq_add_neg,zero_add] using!
    plus hp (reduce k c).2 (constant (-(↑(step₀:ℕ):R)))

theorem diff {Y V : Map} {u : ℕ} (hy : Cost k Y 0) (hv : Cost k V u) :
    Cost k (fun X ↦ Y X - V X) (u + adder w + scaleCost w) := by
  have hp : p = 2^w := by unfold modulus; rfl
  constructor
  · intro i
    simpa only [Prod.fst_sub,Pi.sub_apply,sub_eq_add_neg,zero_add,add_right_comm] using!
      plus hp (hy.1 i) (negate hp (hv.1 i))
  simpa only [Prod.snd_sub,sub_eq_add_neg,zero_add,add_right_comm] using!
    plus hp hy.2 (negate hp hv.2)

end

/-! ## Polynomial cost of the shared iterative circuit -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "step₀" => 2^(width (FreeSet.index k)-3)

noncomputable def stage (P : Polynomial ℕ) := OnePairPhase.size (BinaryGate.work P)
noncomputable def total (P : Polynomial ℕ) := (Polynomial.X+1)^2 * stage P

theorem gates (c : Col) {F : Map} (P : Polynomial ℕ) (hf : Cost k F (P.eval k)) :
    Builds W (pull (advance k c F) W) ((stage P).eval k) := by
  let G := fun X ↦ put k c X (prepare step₀ (row k c X))
  have hs : Builds W (pull G W) ((d+1)*n*w*adder w) := bundle (supply k c (feed k c))
  have hd := diff k (reduce k c) (compose k hs hf)
  have hb : Cost k (fun X ↦ step step₀ (withRow k c X F) (row k c X))
      ((BinaryGate.work P).eval k) :=
    ⟨fun i ↦ (hd.1 i).budget (BinaryGate.budget k P),hd.2.budget (BinaryGate.budget k P)⟩
  rw [stage,OnePairPhase.size,Polynomial.eval_mul]
  exact (bundle (supply k c hb)).budget (OnePairPhase.work k _)

/-- Compose complete bundles between rounds. A computed column can feed
every gate in the next round without rebuilding its previous circuit. -/
theorem chain (c : Col) {F : ℕ → Map} (P : Polynomial ℕ) {r : ℕ}
    (hf : ∀ u < r, Cost k (F u) (P.eval k)) :
    Builds W (pull (iterate k c F r) W) (r * (stage P).eval k) := by
  induction r with
  | zero =>
    rw [zero_mul]
    apply Builds.wires
    rintro _ ⟨f,hf,rfl⟩
    exact hf
  | succ r ih =>
    let G := advance k c (F r)
    have hg := gates k c P (hf r (Nat.lt_succ_self _))
    have hs := hg.series ((ih (fun u hu ↦ hf u (Nat.lt_succ_of_lt hu))).subst G)
    rw [Nat.succ_mul,add_comm (r * _)]
    have he : iterate k c F (r+1) = fun X ↦ iterate k c F r (G X) := by
      funext X
      rw [iterate]
    rw [he]
    simpa only [pull,Set.image_image,Function.comp_def] using! hs

theorem circuit (c : Col) {F : ℕ → Map} (P : Polynomial ℕ)
    (hf : ∀ u < t, Cost k (F u) (P.eval k)) :
    Cost k (recoder k c F) ((total P).eval k) := by
  have ht : t ≤ (k+1)^2 := (Nat.div_le_self _ _).trans (IntervalTriangle.widths k).2.2
  have h := compose k (chain k c P hf) (read_cost k c)
  have hh : t * (stage P).eval k + 0 ≤ (total P).eval k := by
    simp only [total,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,add_zero]
    exact Nat.mul_le_mul_right _ ht
  exact ⟨fun i ↦ (h.1 i).budget hh,h.2.budget hh⟩

end

/-! ## Public same-weight refresh suffices for the full game -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

def Available (z u : ℕ) :=
  ∃ (c : Col) (F : Map), Cost k F u ∧
    2 * ((n:ℝ) * risk k c F) ≤ (limit z k : ℝ)+1

theorem sufficient (h : RefreshStep.Ready k) (z : ℕ) (P : Polynomial ℕ)
    (hf : Available k z (P.eval k)) : BitScale.Single k z ((total P).eval k) := by
  obtain ⟨c,F,hg,hp⟩ := hf
  refine ⟨c,recoder k c (fun _ ↦ F),circuit k c P (fun _ _ ↦ hg),?_⟩
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (failure k h c F) (Nat.cast_nonneg _)) (by norm_num)).trans hp

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem family (hl : regular) (z : ℕ) (P : Polynomial ℕ)
    (hs : ∀ᶠ i in atTop, Available i z (P.eval i)) : Operational.Reusable noise ∧ Full := by
  refine BitScale.single hl z (total P) ?_
  filter_upwards [RefreshStep.ready,hs] with i hi hh using sufficient i hi z P hh

end

end FormalProof4FHE.LWE.GSWOneCircular.PublicRefresh
