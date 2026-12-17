import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFitFamily

/-! # Only the hidden quadratic columns enter the pair condition -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer.Fit
open Restriction Prediction GSWSelfKey GSWSampling Tangent.Clique
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n q d : ℕ}

theorem affine_transfer (F G : Finset (Fin d) → ZMod q) (a : Fin d → ZMod q) (b : ZMod q)
    (h : ∀ i j, i ≠ j → F {i,j} = G {i,j} - (a i + a j + b)) (L : ℕ) :
    Flat G L → Flat F L := by
  rintro (hd | ⟨t,c,hc⟩)
  · exact Or.inl hd
  refine Or.inr ⟨t,c + (a t + a t + b),fun i j hi hj hij ↦ ?_⟩
  have he : reduced F t i j - (c + (a t + a t + b)) = reduced G t i j - c := by
    rw [reduced, reduced, h i j hij, h i t hi, h j t hj]
    abel
  rw [he]
  exact hc i j hi hj hij

variable (g : GSWGadget.Parameters q) (p : ℕ) (e : Block.Pool.LayoutAt d n)

theorem split_pair (i j : Fin d) (h : i ≠ j) :
    (Restriction.hidden e (bits {i,j}) : Fin n → ZMod q) =
      Restriction.hidden e (bits {i}) + Restriction.hidden e (bits {j}) := by
  funext x
  obtain ⟨v,rfl⟩ := e.surjective x
  cases v with
  | inr k => simp [Restriction.hidden, join]
  | inl k =>
    by_cases hk : k = i
    · simp [Restriction.hidden, join, binaryEmbed, bits, hk,h]
    simp [Restriction.hidden, join, binaryEmbed, bits, hk]

variable [NeZero q] (z : Outside g p d n) (H : Update q d (errorCount g n p))
local notation "M" => errorCount g n p

def inner (A : Masks q d M) (j : Fin M) (S : Finset (Fin d)) :=
  H.signal (bits S) 0 A j - internal e g p (bits S) j

theorem transfer (A : Masks q d M) (j : Fin M) (L : ℕ) :
    Flat (inner g p e H A j) L → Flat (phaseError g p e z H A j) L := by
  let y : Fin n → ZMod q := known e z.1
  let lin := fun x : Fin n → ZMod q ↦ vecMul x (Layout.affine g n p) j +
    vecMul x (derivative g p y) j
  refine affine_transfer _ _ (fun i ↦ lin (Restriction.hidden e (bits {i})))
    (lin y - Layout.cross g n p y j) ?_ L
  intro i k hik
  have he := Shear.quadratic g p (join e Bool (bits {i,k},z.1))
  unfold Shear.missing at he
  rw [phaseError, inner, sub_eq_iff_eq_add'.mp he, Restriction.split, polar, internal,
    split_pair e i k hik]
  simp only [lin, y, add_vecMul, Pi.add_apply, Pi.sub_apply]
  abel

noncomputable def innerRisk (L : ℕ) :=
  Pr[fun A ↦ ¬∀ j, Flat (inner g p e H A j) (L / 12) | ($ᵗ Masks q d M)].toReal

theorem average_le (L : ℕ) :
    average g p e (fun _ ↦ H) L ≤ innerRisk g p e H L := by
  refine Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_
  unfold risk innerRisk
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  intro A _ hf ht
  exact hf (fun j ↦ transfer g p e y H A j _ (ht j))

def publicPlans (hs : ∀ j ∈ H.source, j.val < p) :=
  plans g p e (fun _ ↦ H) (fun y ↦ public_silent g p e y H hs)

theorem circular_of_inner {r : ℕ → ℕ} (D : ∀ k, ViewObserver k)
    (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
    (U : ∀ k, Update (modulus k) (r k) (count k))
    (ht : ∀ k, ∀ j ∈ (U k).source, j.val < publicSamples k)
    (hq : ∀ k, DegreeTwo (U k))
    (K : ℕ → ℕ) (Q : Polynomial ℕ)
    (hb : ∀ k, K k ≤ (Q.eval k + 1) * (narrowPrecision k + weight k))
    (hu : ∀ k, (U k).Small (narrowPrecision k) (K k))
    (hc : negligible (fun k ↦ ENNReal.ofReal (Flood.cost D E
      (fun t ↦ publicPlans (native t) (publicSamples t) (E t) (U t) (ht t)) k)))
    (hm : negligible (fun k ↦ ENNReal.ofReal
      (innerRisk (native k) (publicSamples k) (E k) (U k) (weight k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine circular D E (fun k _ ↦ U k) (fun k y ↦ public_silent _ _ _ y _ (ht k))
    (fun k _ ↦ hq k) K Q hb (fun k _ ↦ hu k) hc ?_
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal
    (average_le _ _ _ (U k) _)) hm

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer.Fit
