import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFitUpdate

/-! # One weight-two comparison for all Hamming layers -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer.Fit
open Restriction Prediction GSWSelfKey GSWSampling Tangent.Clique
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n q d : ℕ} [NeZero q]

def reduced (F : Finset (Fin d) → ZMod q) (t i j : Fin d) :=
  F {i,j} - F {i,t} - F {j,t}

/-- One pivot t and one scalar c per output column. -/
def Flat (F : Finset (Fin d) → ZMod q) (L : ℕ) : Prop :=
  d = 0 ∨ ∃ (t : Fin d) (c : ZMod q), ∀ i j, i ≠ t → j ≠ t → i ≠ j →
    magnitude (reduced F t i j - c) ≤ L

theorem pairs (F : Finset (Fin d) → ZMod q) (L : ℕ) (h : Flat F L) : Pairs F L := by
  rcases h with hd | ⟨t,c,hc⟩
  · subst d
    exact ⟨0,0,fun i ↦ Fin.elim0 i⟩
  refine ⟨fun i ↦ if i = t then 0 else F {i,t} + c, -c, ?_⟩
  intro i j hij
  by_cases hi : i = t
  · subst i
    rw [Finset.pair_comm]
    simpa [hij.symm] using (zero_le (q := q) L)
  by_cases hj : j = t
  · subst j
    simpa [hij] using (zero_le (q := q) L)
  simp only [hi,hj,↓reduceIte]
  rw [show F {i,j} - (F {i,t} + c + (F {j,t} + c) + -c) = reduced F t i j - c
    by unfold reduced; abel]
  exact hc i j hi hj hij

variable (g : GSWGadget.Parameters q) (p : ℕ) (e : Block.Pool.LayoutAt d n)
  (z : Outside g p d n) (H : Update q d (errorCount g n p))
local notation "M" => errorCount g n p

theorem public_silent (hs : ∀ j ∈ H.source, j.val < p) : Silent g p e z H := by
  intro j hj S
  rw [Direct.signal, Pi.sub_apply, Pi.add_apply]
  let u : Fin p := ⟨j.val,hs j hj⟩
  have he : j = Fin.castAdd (GSWQuadraticPreimageGSW.columns g n) u := Fin.ext rfl
  rw [he]
  simp [Layout.affine, Layout.cross, vecMul, dotProduct]

noncomputable def risk (L : ℕ) :=
  Pr[fun A ↦ ¬∀ j, Flat (phaseError g p e z H A j) (L / 12) |
    ($ᵗ Masks q d M)].toReal

theorem failure_le (w : Fin (d+1)) (h : Silent g p e z H) (hq : DegreeTwo H) (L : ℕ) :
    failure g p e z (fitted g p e z H w h) w L ≤ risk g p e z H L := by
  unfold failure risk
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  intro A _ hf ht
  exact hf (pass g p e z H w h hq A L (fun j ↦ pairs _ _ (ht j)))

variable (C : Outside g p d n → Update q d (errorCount g n p))
  (hs : ∀ y, Silent g p e y (C y))

def plans (hs : ∀ y, Silent g p e y (C y)) (w : Fin (d+1)) (y : Outside g p d n) :=
  fitted g p e y (C y) w (hs y)

noncomputable def average (L : ℕ) := 𝔼 y, risk g p e y (C y) L

theorem miss_le (hq : ∀ y, DegreeTwo (C y)) (L : ℕ) :
    miss g p e (plans g p e C hs) L ≤ average g p e C L := by
  unfold miss average
  refine Finset.expect_le_expect fun y _ ↦ Finset.expect_le Finset.univ_nonempty fun a _ ↦ ?_
  exact failure_le g p e y (C y) (ticket a) (hs y) (hq y) L

theorem circular {r : ℕ → ℕ} (D : ∀ k, ViewObserver k)
    (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
    (U : ∀ k, Outside (native k) (publicSamples k) (r k) (dimension k) →
      Update (modulus k) (r k) (count k))
    (ht : ∀ k y, Silent (native k) (publicSamples k) (E k) y (U k y))
    (hq : ∀ k y, DegreeTwo (U k y))
    (K : ℕ → ℕ) (Q : Polynomial ℕ)
    (hb : ∀ k, K k ≤ (Q.eval k + 1) * (narrowPrecision k + weight k))
    (hu : ∀ k y, (U k y).Small (narrowPrecision k) (K k))
    (hc : negligible (fun k ↦ ENNReal.ofReal (Flood.cost D E
      (fun t ↦ plans (native t) (publicSamples t) (E t) (U t) (ht t)) k)))
    (hm : negligible (fun k ↦ ENNReal.ofReal
      (average (native k) (publicSamples k) (E k) (U k) (weight k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine Layer.circular D E (fun k ↦ plans (native k) (publicSamples k) (E k) (U k) (ht k))
    (fun k w y ↦ degree _ _ _ _ _ w (ht k y) (hq k y)) K Q hb
    (fun k w y ↦ small _ _ _ _ _ w (ht k y) (hu k y)) hc ?_
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal
    (miss_le _ _ _ _ (ht k) (hq k) _)) hm

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer.Fit
