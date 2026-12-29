import FormalProof4FHE.LWE.GSWOneCircularGroupOffsetsLayout

/-! # Projecting simultaneous adjustments of the stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupOffsets
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open SparseSigns (twice)
open Transversal (pick)
open LabeledProjection (Simulates)
open OuterLWE (value)
open IntervalDepth (observe)
open NativeParity (offset_run)
open SparseClique (encode)

/-! ## A single translation for every simultaneous choice -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "fee" => IntervalFifteen.price k
local notation "halfN" => SparseSigns.half k
local notation "Select" => Fin (FreeSet.amount k) → Fin ((2*(k+1)^4))
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)
local notation "Member" => Fin (FreeSet.amount k) → Fin (2*(k+1)^4) → Affine.Body k

theorem realize (e : Layout) (t : Ks) (x : Select) (s : Ks) (hs : s = FreshSphere.flip t (pick e x))
    (a : Ks) (u : Member) (z : Y) (F : offer) :
    value k µ F s (SparseSigns.place k t (encode halfN s a (pick e x)).2 z +
        unary k t (includeAll k e u)) =
      observe k µ F s (sig s - SparseClique.shift k a (pick e x) + (z + ∑ i, u i (x i))) := by
  have hx : FreshSphere.flip s (pick e x) = t := by
    rw [hs]
    exact (FreeSet.move (pick e x)).symm_apply_apply t
  have he := SparseSigns.phase k halfN s a (pick e x)
    ((Transversal.pick_size e x).trans (twice k).symm) z
  rw [hx] at he
  rw [OuterLWE.value,offset_run,add,he,hs,inside,add_assoc]
  rfl

theorem point (hk : FreeSet.Ready k) (e : Layout) (t : Ks)
    {J : Type} [Fintype J] (hj : Fintype.card J ≤ K^halfN)
    (signs : (Select) → Ks) (tag : (Select) → J) (u : J → Member) (z : J → Y)
    (F : J → offer) {ε : ℝ} (hc : ∀ j, Simulates k (F j) ε) :
    (𝔼 x : Select, SparseSigns.gap k (FreshSphere.flip t (pick e x))
      (signs x) (pick e x) (z (tag x) + ∑ i, u (tag x) i (x i)) (F (tag x))) ≤ fee ε := by
  let S := choices k e
  let r := enumerate k e
  let _ : Nonempty S := ⟨r (fun _ ↦ ⟨0,by positivity⟩)⟩
  let code (A : S) := ((encode halfN (FreshSphere.flip t A.val)
    (signs (r.symm A)) A.val).2,tag (r.symm A))
  have H := LabeledProjection.translated_bound k _ _
    (SparseSigns.energy k (plenty k e hk hj) t code) (fun p ↦ F p.2) (fun p ↦ hc p.2)
    (fun p ↦ SparseSigns.place k t p.1 (z p.2) + unary k t (includeAll k e (u p.2)))
  refine le_trans (le_of_eq ?_) H
  refine Fintype.expect_equiv r _ _ fun x ↦ ?_
  have hv : (r x).val = pick e x := rfl
  simp only [code,Equiv.symm_apply_apply,hv,realize k e t x _ rfl,SparseSigns.gap]

end

/-! ## Uniform comparison with the flipped key and a label -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "fee" => IntervalFifteen.price k
local notation "halfN" => SparseSigns.half k
local notation "Select" => Fin (FreeSet.amount k) → Fin ((2*(k+1)^4))
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)
local notation "Member" => Fin (FreeSet.amount k) → Fin (2*(k+1)^4) → Affine.Body k

/-- The center, hidden selection, signs and extra label are averaged before
comparison. The absolute value inside high is taken at each fixed draw. -/
def Bound (b : ℕ) (δ : ℝ) :=
  ∀ (e : Layout) {J : Type} [Fintype J], Fintype.card J ≤ K^halfN →
  ∀ (signs : Ks → (Select) → Ks) (tag : Ks → (Select) → J)
    (u : Ks → J → Member) (z : Ks → J → Y) (F : Ks → J → offer),
    (∀ t j, Mixture wire (F t j) b) →
      (𝔼 x : Select, 𝔼 s : Ks,
        let t := FreshSphere.flip s (pick e x)
        let j := tag s x
        SparseSigns.high k s (signs s x) (pick e x) (z t j + ∑ i, u t j i (x i)) (F t j)) ≤ δ

theorem finite (hk : FreeSet.Ready k) {b : ℕ} {ε : ℝ}
    (hc : ∀ D : offer, Mixture wire D b → Simulates k D ε) :
    Bound k b (fee ε + toll) := by
  intro e J _ hj signs tag u z F hf
  let _ : Nonempty (Select) := ⟨fun _ ↦ ⟨0,by positivity⟩⟩
  let s (t : Ks) (x : Select) := FreshSphere.flip t (pick e x)
  have hu := Finset.expect_le (s := Finset.univ) Finset.univ_nonempty
    (fun t _ ↦ point k hk e t hj (fun x ↦ signs (s t x) x) (fun x ↦ tag (s t x) x)
      (u t) (z t) (F t) (fun j ↦ hc _ (hf t j)))
  rw [Finset.expect_comm] at hu
  refine le_trans ?_ (add_le_add hu le_rfl)
  conv_rhs => rw [← Finset.expect_const (ι := Select) Finset.univ_nonempty toll,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  conv_rhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty toll,
    ← Finset.expect_add_distrib]
  rw [← Fintype.expect_equiv (FreeSet.move (pick e x))
    (fun t ↦ SparseSigns.high k (s t x) (signs (s t x) x) (pick e x)
      (z t (tag (s t x) x) + ∑ i, u t (tag (s t x) x) i (x i)) (F t (tag (s t x) x))) _ ?_]
  · exact Finset.expect_le_expect fun _ _ ↦ SparseSigns.smooth k _ _ _ _ _
  intro t
  have he : FreshSphere.flip (FreeSet.move (pick e x) t) (pick e x) = t :=
    (FreeSet.move (pick e x)).symm_apply_apply t
  dsimp only
  rw [he]
  rfl

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, FreeSet.Ready i → Bound i (P.eval i) (δ i) := by
  obtain ⟨ε,he,hc⟩ := LabeledProjection.family hl P
  exact ⟨_,negligible_ofReal_add (IntervalFifteen.price_small he) ActiveProducts.loss_small,
    fun i hi ↦ finite i hi (hc i)⟩

end FormalProof4FHE.LWE.GSWOneCircular.GroupOffsets
