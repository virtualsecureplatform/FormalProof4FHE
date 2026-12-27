import FormalProof4FHE.LWE.GSWOneCircularMiddleSphereCounting

/-! # Fresh GSW with an arbitrary prescribed center -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MiddleSphere

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (sphere flip_eq flip_inv)
open FreshSphere renaming flip → turn
open NativeShort (dif mem_dif)
open NativeBlock (Price)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Fresh noisy observations with the secret on a Hamming sphere -/

section

open NativeResize (query query_gate query_fresh query_fair)
open NativeHints (translated as_message)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "X" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "wires" => StoredParity.Circuit.wires k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "gap" => NativeBlock.loss k (fresh k)

variable {d m j : ℕ} {δ : ℝ} {L : Type} [Fintype L]

theorem priced (P : Polynomial ℕ)
    (hp : Price k (fresh k) d ((queryPoly P).eval k) m δ)
    (a : Ks → L) (ha : Fintype.card L ≤ m)
    (D : L → offer) (hd : ∀ i, Mixture wires (D i) (P.eval k)) (z : L → X) :
    BlockBound d (fun s ↦ |score (translated k s (z (a s))) (D (a s)) -
      score idealView (D (a s))|) δ := by
  intro s T ht
  let F (l : L) := query k (D l) (z l)
  have hg (l : L) := query_gate k (D l) P (hd l) (z l)
  let f := fun t ↦ gap (F (a t)) t
  have h : (𝔼 t, f (Interaction.replace T s t)) ≤ δ := by
    rw [NativeBlock.average_cell ht s f]
    refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
    let e := Interaction.layout ht
    let u := NativeBlock.exterior ht s b
    exact hp e u L ha (fun x ↦ a (Restriction.join e Bool (x,u))) F hg
  simpa only [f,F,NativeBlock.loss,query_fresh,query_fair] using h

theorem fresh_bound (P : Polynomial ℕ)
    (hp : Price k (fresh k) d ((queryPoly P).eval k) m δ) (hδ : 0 ≤ δ)
    (c : Ks) (hj : d ≤ 2*j) (hu : d ≤ 2*(N-j)) (hr : j ≤ N)
    (a : Ks → L) (ha : Fintype.card L ≤ m)
    (D : L → offer) (hd : ∀ i, Mixture wires (D i) (P.eval k)) (u v : L → X) :
    (𝔼 s ∈ sphere c j, |score (translated k s (u (a s))) (D (a s)) -
      score (translated k s (v (a s))) (D (a s))|) ≤
        (N+1:ℝ)*δ + (N+1:ℝ)*δ := by
  have hh (z : L → X) := layers c _ (fun _ ↦ abs_nonneg _) hδ (priced k P hp a ha D hd z) hj hu hr
  refine le_trans ?_ (add_le_add (hh u) (hh v))
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦
    (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end

theorem prior (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P J : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ᶠ i in atTop, ∀ (c : Bits (dimension i)) (j : ℕ),
        dims (atRoot i) ≤ 2*j → dims (atRoot i) ≤ 2*(dimension i-j) → j ≤ dimension i →
        ∀ (L : Type) [Fintype L] (a : Bits (dimension i) → L), Fintype.card L ≤ J.eval i →
        ∀ (D : L → ViewObserver i), (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
        ∀ u v : L → HelperEntropy.Observation i,
        (𝔼 s ∈ sphere c j, |score (translated i s (u (a s))) (D (a s)) -
          score (translated i s (v (a s))) (D (a s))|) ≤ γ i := by
  obtain ⟨δ,hδ,h⟩ := NativeScale.pricing dims hd hl (queryPoly P) J
  have hs : negligible (fun i ↦ ENNReal.ofReal (((dimension i:ℝ)+1)*δ i)) := by
    simpa only [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one]
      using scaled (size+1) hδ
  refine ⟨_,negligible_ofReal_add hs hs,?_⟩
  filter_upwards [h] with i hi
  intro c j hj hu hr L _ a ha D hD u v
  exact fresh_bound i P hi.2 hi.1 c hj hu hr a ha D hD u v

end

/-! ## Known nearby messages and the real stored-key comparison -/

section

open NativeResize (query query_gate query_fresh query_fair)
open NativeHints (translated as_message)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)

open StoredParity.Circuit (Circular)

def radius (i : ℕ) := (atRoot i+1)^2

theorem radius_le (i : ℕ) (hi : 4096 ≤ i) : 4 * radius i ≤ 17*(i+1) := by
  have hx := FreshSphere.aux i hi
  rw [twoWidths] at hx
  unfold radius
  omega

theorem fits_radius : ∀ᶠ i in atTop, 2 * radius i ≤ dimension i := by
  filter_upwards [eventually_ge_atTop 4096] with i hi
  have h := radius_le i hi
  have hn : 17*(i+1) ≤ (i+1)^5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((show 17 ≤ i+1 by omega).trans (Nat.le_self_pow (by decide) _))
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  omega

theorem hints (hl : Hard twoWidths) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L] (j : ℕ)
        (a : Bits (dimension i) → Bits (dimension i) → L)
        (D : Bits (dimension i) × L → ViewObserver i)
        (u v : Bits (dimension i) × L → Bits (dimension i)),
        radius i ≤ j → j + radius i ≤ dimension i → Fintype.card L ≤ J.eval i →
        (∀ t, Mixture (StoredParity.Circuit.wires i) (D t) (P.eval i)) →
        (𝔼 s, 𝔼 t ∈ sphere s j,
          |observe i (D (t,a s t)) s (u (t,a s t)) -
            observe i (D (t,a s t)) s (v (t,a s t))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := prior twoWidths twoWidths_fits hl P J
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro L _ j a D u v hj hv hc hD
  rw [swap]
  refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_
  simp_rw [as_message]
  have hr : twoWidths (atRoot i) = 2 * radius i := rfl
  exact hi t j (by omega) (by omega) (by omega) L (fun s ↦ a s t) hc
    (fun l ↦ D (t,l)) (fun _ ↦ hD _) (fun l ↦ stamp (native i) (publicSamples i) (u (t,l)))
    (fun l ↦ stamp (native i) (publicSamples i) (v (t,l)))

end

end FormalProof4FHE.LWE.GSWOneCircular.MiddleSphere
