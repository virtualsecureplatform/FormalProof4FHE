import FormalProof4FHE.LWE.GSWOneCircularHiddenPositionsSecurity
import FormalProof4FHE.LWE.GSWOneCircularCliqueRangeBand

/-! # Signed pair changes with additional public information -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ShortClique

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

/-! ## Advice for correcting arbitrary signs on a hidden subset -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)

local notation "set" => Finset (Fin (dimension k))

local notation "bag" j:arg => HiddenPositions.Choices (dimension k) j
local notation "opts" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "codes" h:arg => SparseClique.Code (dimension k) h
local notation "eff" d:arg => ((1/2:ℝ)^k + risk k d)

theorem exchange (r : ℕ) (f : Ks → (set) → ℝ) :
    (𝔼 s, 𝔼 U ∈ supports N r, f s U) =
      𝔼 p : (Ks × bag r), f (FreshSphere.flip p.1 p.2.val) p.2.val := by
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  symm
  refine Finset.expect_bij (fun x _ ↦ x.val) (fun x _ ↦ x.property) ?_
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun U h ↦ ⟨⟨U,h⟩,Finset.mem_univ _,rfl⟩)
  intro x _
  let e := Function.Involutive.toPerm (fun s : Ks ↦ FreshSphere.flip s x.val)
    (fun s ↦ HiddenPositions.undo s x.val)
  exact Fintype.expect_equiv e _ _ (fun _ ↦ rfl)

def draw (h : ℕ) (p : Ks × bag (2*h)) := HiddenPositions.key k Subtype.val p

def describe (h : ℕ) (a : opts) (p : Ks × bag (2*h)) : codes h :=
  encode h (draw k h p) (a (draw k h p) p.2.val) p.2.val

theorem reveal (h : ℕ) (a : opts) (p : Ks × bag (2*h)) :
    (describe k h a p).1 = p.1 := HiddenPositions.undo _ _

def Fits (h d side : ℕ) :=
  Enough k d (2*h) ((dimension k).choose (2*h)) ((few N h).card * side)

variable {J : Type} [Fintype J]

def visible (h : ℕ) (a : opts) (u : Ks → (set) → J) (p : Ks × bag (2*h)) :=
  (describe k h a p,u (draw k h p) p.2.val)

theorem energy {h d : ℕ} (hn : 2*h ≤ N) (a : opts) (u : Ks → (set) → J)
    (hc : Fits k h d (Fintype.card J)) :
    Energy k (draw k h) (visible k h a u) d (eff d) := by
  have : Nonempty (bag (2*h)) := Fintype.card_pos_iff.mp
    (by rw [HiddenPositions.volume]; exact Nat.choose_pos hn)
  let v := fun p : Ks × bag (2*h) ↦ ((describe k h a p).2,u (draw k h p) p.2.val)
  have he := HiddenPositions.energy k (S := bag (2*h)) (j := 2*h)
    (d := d) Subtype.val (fun x ↦ (HiddenPositions.size x).le) Subtype.val_injective v
    (by rw [HiddenPositions.volume,Fintype.card_prod,Fintype.card_coe]; exact hc)
  intro C f hf
  have hh := he C (fun b ↦ f ((b.1,b.2.1),b.2.2))
    (fun b ↦ hf ((b.1,b.2.1),b.2.2))
  have hv (p : Ks × bag (2*h)) :
      (((label v p).1,(label v p).2.1),(label v p).2.2) = visible k h a u p := by
    exact Prod.ext (Prod.ext (reveal k h a p).symm rfl) rfl
  simp only [hv] at hh
  exact hh

end

/-! ## Response changes with a translated comparison and additional advice -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "adj" => observeBody k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

local notation "bag" j:arg => HiddenPositions.Choices (dimension k) j
local notation "opts" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "codes" h:arg => SparseClique.Code (dimension k) h

local notation "tag" h:arg s:arg U:arg a:arg u:arg => (encode h s (a s U) U,u s U)
variable {J : Type}

noncomputable def gap (h : ℕ) (a : opts) (u : Ks → (set) → J)
    (D : codes h × J → offer) (z : codes h × J → Y) (Z : codes h × J → obs) :=
  𝔼 s, 𝔼 U ∈ supports N (2*h),
    let v := tag h s U a u
    |adj (D v) s (sig s - shift k (a s U) U + z v) - score (translated k s (Z v)) (D v)|

theorem equality (h : ℕ) (a : opts) (u : Ks → (set) → J)
    (D : codes h × J → offer) (z : codes h × J → Y) (Z : codes h × J → obs) :
    gap k h a u D z Z =
      𝔼 p : Ks × bag (2*h),
        let v := visible k h a u p
        |score (translated k (draw k h p) (translate k (center (modulus k) v.1) (z v))) (D v) -
          score (translated k (draw k h p) (Z v)) (D v)| := by
  rw [gap,exchange]
  refine Finset.expect_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [SparseClique.identity k h _ _ _ (HiddenPositions.size p.2)]
  rfl

noncomputable def charge (k d : ℕ) (ε : ℝ) :=
  FreshEntropy.loss k * (ε + ((1/2:ℝ)^k + risk k d)) +
    FreshEntropy.loss k * (ε + ((1/2:ℝ)^k + risk k d))

theorem finite [Fintype J] {d g h : ℕ} {ε : ℝ}
    (hh : Close k d g ε) (hn : 2*h ≤ N) (hc : Fits k h d (Fintype.card J))
    (a : opts) (u : Ks → (set) → J)
    (D : codes h × J → offer) (z : codes h × J → Y) (Z : codes h × J → obs)
    (hD : ∀ t, Mixture wire (D t) g) : gap k h a u D z Z ≤ charge k d ε := by
  have : Nonempty (bag (2*h)) := Fintype.card_pos_iff.mp
    (by rw [HiddenPositions.volume]; exact Nat.choose_pos hn)
  have ht := ProjectionTest.translated_bound k _ _ (energy k hn a u hc) D (fun j ↦ hh _ (hD j))
  rw [equality,charge]
  refine le_trans ?_ (add_le_add (ht (fun v ↦ translate k (center (modulus k) v.1) (z v))) (ht Z))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun p _ ↦ ?_
  exact (abs_sub_le _ (score fair (D (visible k h a u p))) _).trans
    (add_le_add le_rfl (abs_sub_comm _ _).le)

theorem constant (h : ℕ) (D : offer) (z : Y) (a : opts) :
    changeGap k h D z a = gap k h a (fun _ _ ↦ ()) (fun _ ↦ D) (fun _ ↦ z)
      (fun _ ↦ stamp (native k) Pub (blank k)) := by
  simp only [changeGap,gap,as_message]

end

end FormalProof4FHE.LWE.GSWOneCircular.ShortClique
