import FormalProof4FHE.LWE.GSWOneCircularPanelFamilyEnergy

/-! # Bounding each mask column using the joint energy of all tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelFamily
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux index)
open UniformCharge (eval)
open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel)
open FreshEntropy (before)
open LocalReserve (average total triangle convex)
open ProjectedBatch (rate branch exact_slice atStep begin_eq end_eq)
open OuterLWE (value)
open LabeledProjection (Simulates)
open SparseClique (few encode)
open SparseSigns (Room place realize high smooth)

/-! ## Choosing the circuit by the full index and the translation by a compressed label -/

section
variable (k : ℕ)
local notation "W" => width k
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)
local notation "RingK" => ZMod (modulus k)
local notation "χ" => noise k
local notation "μ" => OuterLWE.draw k (noise k) (FreeSet.index k) (aux k)
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

variable {S J : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k)) (tag : S → J)

def Overlap (l : ℕ) :=
  ∀ (C : Fin (aux k) → Ks) (f : J → BinaryAux.Image k (aux k) → S → ℝ),
    (∀ a v, (∑ i, (f a v i)^2) ≤ l) →
      (𝔼 i, |f (tag i) (BinaryAux.code C (key i)) i|) ≤ β

variable {l : ℕ} (h : Overlap k key tag l) (D : S → ViewObserver k)
  (hd : Energy k key D l) {ε : ℝ} (hc : ∀ i, Simulates k (D i) ε)
include h hd hc

theorem coefficient (c : Col) (j : ℕ) (z : J → Obs) (y : RingK) :
    (𝔼 x, |probe (key x)
      (fun a ↦ branch k χ (D x) c j (key x) (z (tag x)) a y)|) ≤ ε + β := by
  let g := fun (a : J) (i : S) (X : Obs) ↦
    probe (key i) (panel k (D i) c j (fun _ ↦ z a) (X + (0,Pi.single c y)) (key i))
  have hb : (𝔼 x, |expectation μ (fun X ↦ g (tag x) x (X (key x)))|) ≤ β := by
    refine convex μ (fun X x ↦ g (tag x) x (X (key x))) ?_
    intro X hX
    obtain ⟨C,b,hv⟩ := OuterLWE.factors k χ (FreeSet.index k) (aux k) X hX
    simp only [hv]
    refine h C (fun a t i ↦ g a i (b t)) ?_
    intro a t
    have ha := hd c j (b t + (0,Pi.single c y) + z a)
    unfold rows eval at ha
    unfold g RowColumn.panel PairBalance.test
    exact ha
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← Finset.expect_const (ι := S) Finset.univ_nonempty ε,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  unfold g
  rw [← ProjectedBatch.model k μ (D x) c j (key x) (fun _ ↦ z (tag x)) y]
  exact RowColumn.continuity k (key x) _ _ fun _ ↦ hc x (key x) _

theorem digit (c : Col) (j : ℕ) (z : J → Obs) :
    (𝔼 x, |layer k j (rate k χ (D x) c (key x) (z (tag x))) 0|) ≤
      (ε+β) + (ε+β) := by
  let G := fun (u : ℕ) (x : S) ↦
    probe (key x) (fun a ↦ avg k u (branch k χ (D x) c j (key x) (z (tag x)) a) 0)
  have hb (u : ℕ) : (𝔼 x, |G u x|) ≤ ε+β := by
    simp only [G,RowColumn.probe_avg]
    exact average (fun x (b : RingK) ↦ probe (key x)
      (fun a ↦ branch k χ (D x) c j (key x) (z (tag x)) a (2^u*b)))
      (fun b ↦ coefficient k key tag h D hd hc c j z (2^u*b))
  have he (x : S) : layer k j (rate k χ (D x) c (key x) (z (tag x))) 0 =
      G (j+1) x - G j x := by
    rw [← exact_slice]
    exact NativeDiagonal.probe_linear (key x) _ _
  simp_rw [he]
  exact triangle _ _ (hb _) (hb _)

theorem column (z : J → Obs) (c : Col) :
    (𝔼 x, |atStep k χ (D x) (z (tag x)) (key x) c.val -
      atStep k χ (D x) (z (tag x)) (key x) (c.val+1)|) ≤
      W * ((ε+β) + (ε+β)) := by
  let Z (v : Y) (a : J) := z a + (0,before k c.val v)
  let F (v : Y) (x : S) := rate k χ (D x) c (key x) (Z v (tag x))
  have he (x : S) : atStep k χ (D x) (z (tag x)) (key x) c.val -
      atStep k χ (D x) (z (tag x)) (key x) (c.val+1) =
        𝔼 v, ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0 := by
    rw [ProjectedBatch.next]
    simp_rw [← DigitSlice.telescope k (F _ x) 0 (Nat.zero_le W)]
    rw [Finset.expect_sub_distrib]
    simp only [F,Z,atStep,ProjectedBatch.rate,Pi.single_zero,show (0,0) = (0:Obs) from rfl,add_zero]
  simp_rw [he]
  refine average (fun x v ↦ ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0) ?_
  intro v
  have ht := total (Finset.Ico 0 W) (fun x j ↦ layer k j (F v x) 0)
    (fun j _ ↦ digit k key tag h D hd hc c j (Z v))
  rw [Nat.card_Ico,Nat.sub_zero] at ht
  exact ht

theorem translated_bound (z : J → Obs) :
    (𝔼 x, |value k χ (D x) (key x) (z (tag x)) - score idealView (D x)|) ≤
      FreshEntropy.loss k * (ε+β) := by
  let a := (W:ℝ) * ((ε+β) + (ε+β))
  let f (x : S) := atStep k χ (D x) (z (tag x)) (key x)
  have ht : ∀ j ≤ count k, (𝔼 x, |f x 0 - f x j|) ≤ (j:ℝ) * a := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      refine le_trans ?_ (add_le_add (ih (Nat.le_of_succ_le hj))
        (column k key tag h D hd hc z ⟨j,hj⟩))
      rw [← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun x _ ↦ abs_sub_le _ (f x j) _
  have hs := ht _ le_rfl
  simp only [f,begin_eq,end_eq] at hs
  refine hs.trans (le_of_eq ?_)
  unfold a FreshEntropy.loss
  ring

end

/-! ## Charging the joint mask energy across hidden sets -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "fee" => IntervalFifteen.price k
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k

variable {T : Finset (Finset (Fin (dimension k)))} [Nonempty T] {h l : ℕ} {ε : ℝ}

theorem capacity (ht : Room k T h l) (t : Ks) (tag : T → ↥(few N h)) :
    Overlap k (fun A : T ↦ FreshSphere.flip t A.val) tag l := by
  intro C f hf
  obtain ⟨a,v,hv⟩ := FreeSet.label t C ht.1
  simp only [hv]
  refine selected w l (fun x ↦ (tag x,a x))
    (fun i x ↦ f i.1 (v i.2) x) (fun i ↦ hf _ _) ?_
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    mul_right_comm (few N h).card ((2*(2*h)+1)^d) l] using ht.2

theorem point (ht : Room k T h l) (t : Ks) (signs : T → Ks) (F : T → offer)
    (he : Energy k (fun A : T ↦ FreshSphere.flip t A.val) F l)
    (hc : ∀ A, Simulates k (F A) ε) :
    (𝔼 A : T, SparseSigns.gap k (FreshSphere.flip t A.val) (signs A) A.val 0 (F A)) ≤ fee ε := by
  let code (A : T) := (encode h (FreshSphere.flip t A.val) (signs A) A.val).2
  have H := translated_bound k _ _ (capacity k ht t code) F he hc (fun p ↦ place k t p 0)
  refine le_trans (le_of_eq ?_) H
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  have hr := realize k h (F A) (FreshSphere.flip t A.val) (signs A) A.val (ht.1 _ A.property) 0
  rw [show FreshSphere.flip (FreshSphere.flip t A.val) A.val = t from
     (FreeSet.move A.val).symm_apply_apply t] at hr
  simp only [SparseSigns.gap,code,hr]

theorem average_sets (ht : Room k T h l) (signs : Ks → T → Ks) (F : T → offer)
    (he : ∀ t, Energy k (fun A : T ↦ FreshSphere.flip t A.val) F l)
    (hc : ∀ A, Simulates k (F A) ε) :
    (𝔼 A : T, 𝔼 s, high k s (signs s A) A.val 0 (F A)) ≤ fee ε + toll := by
  let hh (t : Ks) := point k ht t (fun A ↦ signs (FreshSphere.flip t A.val) A) F (he t) hc
  have hu := Finset.expect_le (s := Finset.univ) Finset.univ_nonempty (fun t _ ↦ hh t)
  rw [Finset.expect_comm] at hu
  refine le_trans ?_ (add_le_add hu le_rfl)
  conv_rhs => rw [← Finset.expect_const (ι := T) Finset.univ_nonempty toll,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ ↦ ?_
  conv_rhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty toll,
    ← Finset.expect_add_distrib]
  refine le_trans (Finset.expect_le_expect fun s _ ↦
    smooth k s (signs s A) A.val 0 (F A)) (le_of_eq ?_)
  symm
  exact Fintype.expect_equiv (FreeSet.move A.val) _ _ (fun _ ↦ rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.PanelFamily
