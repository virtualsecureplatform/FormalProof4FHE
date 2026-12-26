import FormalProof4FHE.LWE.GSWOneCircularOrientationBudgetRate

/-! # Two-way communication after seeing the normalized key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot square_bound)
open NativeWindow (Clean Shared)
open ProjectionSize (Feasible)
open NativeDisclosure (restored)
open NativeLevel (Fit)

/-! ## Arbitrary two-way communication on the normalized key -/

section

variable (k : ℕ) (D : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Poly" => Polynomial ℕ
local notation "g" => ProjectionSize.length D k
local notation "A" => OrientationBudget.price D k
local notation "m" => 2^(rounds D k)

local notation "R" => ratio D k

/-- Fix all shared data. The key party pays one per bit, and the
orientation party pays price per bit, on each path of the protocol. -/
def Protocol (d : Family) :=
  ∀ X : Obs, Clean k X → ∃ (b : ℕ) (F : Obs → Ks → ℝ),
    b ≤ (A-2)*N ∧ NativeSparse.Random A b F ∧
    ∀ Y s, Clean k Y → Shared k allBits Y X → Pr[= true | d s (save Y)].toReal = F Y s

theorem feasible (hr : 2^16 ≤ R) {f : Family} (hf : Protocol k D f) :
    Feasible k D f := by
  refine ⟨A,rounds D k,_,by unfold rounds; omega,fit k D,enough k D hr,?_⟩
  intro X hx
  obtain ⟨b,F,hb,hu,he⟩ := hf X hx
  refine ⟨b,F,?_,hu,he⟩
  have hc : m*(2*g+k) ≤ N := (reserve k D hr).trans (by rw [dim_formula]; omega)
  have ha := lower k D hr
  have ht : (A-2)*N + N + N = A * N := by
    rw [← Nat.succ_mul,← Nat.succ_mul,show (A-2).succ.succ = A by omega]
  omega

theorem security (hs : ∀ i, D i ≤ dimension i) (hl : Hard D)
    (P : Poly) (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Protocol i D (restored i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply ProjectionSize.original D hs hl P d hd
  filter_upwards [h,eventually_ge_atTop (2^20)] with i hi hk
  exact feasible i D (minimum i D (hs _) (hk.trans (Nat.le_succ i))) hi

end

/-! ## Questions and replies from arbitrary finite alphabets -/

section

variable (k : ℕ) (D : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Poly" => Polynomial ℕ
local notation "A" => OrientationBudget.price D k

/-- For each value of the shared data, any question from type X can be
followed by any answer from type Y. Only their cardinalities matter. -/
def Menu (X Y : Type) (d : Family) :=
  ∀ V : Obs, Clean k V →
    ∃ (ask : Obs → X) (answer : X → Ks → Y) (finish : X → Y → Obs → ℝ),
      (∀ i t W, |finish i t W| ≤ 1) ∧ ∀ W s, Clean k W → Shared k allBits W V →
        Pr[= true | d s (save W)].toReal = finish (ask W) (answer (ask W) s) W

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem encode {Z : Type} [Fintype Z] [Nonempty Z] {u : ℕ}
    (h : Fintype.card Z ≤ 2^u) :
    ∃ (enc : Z → Bits u) (dec : Bits u → Z), Function.LeftInverse dec enc := by
  have hh : Fintype.card Z ≤ Fintype.card (Bits u) := by
    simpa [Bits,Fintype.card_fun] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  exact ⟨e,Function.invFun e,Function.leftInverse_invFun e.injective⟩

theorem Menu.protocol {d : Family} (h : Menu k X Y d) {u b : ℕ}
    (hu : Fintype.card X ≤ 2^u) (hb : Fintype.card Y ≤ 2^b)
    (hc : A*b+u ≤ (A-2)*N) : Protocol k D d := by
  obtain ⟨p,q,hq⟩ := encode hu
  obtain ⟨r,t,ht⟩ := encode hb
  intro V hv
  obtain ⟨ask,answer,finish,hf,he⟩ := h V hv
  have ha := NativeWindow.roundtrip A (fun W ↦ p (ask W)) (fun i s ↦ r (answer (q i) s))
    (fun i l W ↦ finish (q i) (t l) W) (fun i l W ↦ hf _ _ _)
  refine ⟨_,_,hc,NativeWindow.randomized ha,?_⟩
  intro W s hw hs
  rw [he _ _ hw hs,hq _,ht _]

theorem menu (hs : ∀ i, D i ≤ dimension i) (hl : Hard D)
    (P : Poly) (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ (Q R : Type) (_ : Fintype Q) (_ : Fintype R),
      Nonempty Q ∧ Nonempty R ∧ Menu i Q R (restored i (d i)) ∧
      ∃ u b, Fintype.card Q ≤ 2^u ∧ Fintype.card R ≤ 2^b ∧
        OrientationBudget.price D i*b+u ≤ (OrientationBudget.price D i-2)*dimension i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply security D hs hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨Q,R,hQ,hR,hq,hr,hm,u,b,hu,hb,hc⟩ := hi
  exact hm.protocol i D hu hb hc

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationBudget
