import FormalProof4FHE.LWE.GSWOneCircularCountTailsSecurity

/-! # Energy of a projected column on a fixed interior cube -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.LocalReserve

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
open NativeAux (combined mix)
open JointCompression (Close)
open FreshEntropy (reserve)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open HelperEntropy (padding high high_bound modulus_split)
open NativeHints (penalty)
open BoundedMoment
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open PairBalance (test)

open PairRaise (Pair standard inner Safe)

open InsideKey (counts countOn)

open InsideKey (assemble restrict)
open CountTails (word pick Good exponent radix bits fee)
open NativeDiagonal (probe)
open DigitSlice (layer avg addAt)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)

/-! ## Walsh energy on any fixed exterior assignment -/

section

variable {S J X : Type} [Fintype S] [Fintype J] [Fintype X]

theorem uniform (f : S → ℝ) :
    (∑ s, (1 / (Fintype.card S : ℝ)) * f s) = 𝔼 s, f s := by
  rw [← Finset.mul_sum,Fintype.expect_eq_sum_div_card,one_div,div_eq_inv_mul]

theorem convex (P : ProbComp X) (f : X → S → ℝ) {δ : ℝ}
    (h : ∀ x ∈ support P, (𝔼 s, |f x s|) ≤ δ) :
    (𝔼 s, |expectation P (fun x ↦ f x s)|) ≤ δ := by
  rw [← uniform]
  exact FreshEntropy.convex _ (fun _ ↦ by positivity) P f (fun x hx ↦ by rw [uniform]; exact h x hx)

theorem selection [Nonempty S] (k : ℕ) (a : S → J) (f : J → S → ℝ)
    (h : ∀ i, (∑ s, (f i s)^2) ≤ 1)
    (hs : Fintype.card J * 2^(2*k) ≤ Fintype.card S) :
    (𝔼 s, |f (a s) s|) ≤ (1/2:ℝ)^k := by
  rw [← uniform]
  refine (FreshEntropy.selected _ a f h).trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : (Fintype.card S:ℝ) * (1/(Fintype.card S:ℝ))^2 *
      Fintype.card J = Fintype.card J / (Fintype.card S:ℝ) := by
    field_simp
  rw [he,← pow_mul,Nat.mul_comm k 2,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hs

theorem unit {B : Type} [Fintype B] (g : B → ℝ) (h : (∑ s, g s ^ 2) ≤ 1)
    (e : S → B) (he : Function.Injective e) :
    (∑ x, g (e x)^2) ≤ 1 := by
  classical
  rw [← Finset.sum_image (f := fun i ↦ g i ^ 2) he.injOn]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)).trans h

end

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

variable (T : Finset (Fin (dimension k)))

local notation "inside" => {i : Fin (dimension k) // i ∈ T} → Bool
local notation "I" => Label k T

def Fits (d : ℕ) := bits k T.card * d + 2*k ≤ T.card

instance radix_ne (k h : ℕ) : NeZero (radix k h) := ⟨by unfold radix; positivity⟩

theorem capacity {d : ℕ} (h : Fits k T d) :
    Fintype.card (Fin d → ZMod (radix k T.card)) * 2^(2*k) ≤ Fintype.card (inside) := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    radix,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem square (l : I) (g : Ks → ℝ) (h : (∑ s, g s ^ 2) ≤ 1) :
    (∑ x, g (assemble k T l x)^2) ≤ 1 :=
  unit g h (assemble k T l) (Function.LeftInverse.injective (InsideKey.restrict_eq k T l))

end

/-! ## Pricing a compressed draw separately for each exterior value -/

section

theorem price_loss {J M : Type} [Fintype J] [DecidableEq J] {d L p : ℕ}
    (hL : 0 < L) (hs : 2*Fintype.card J*p ≤ L^2) (C : Fin d → J → Bool)
    (f : (J → Bool) → M → ℝ) (hf : ∀ x v, |f x v| ≤ 1) (v a : (J → Bool) → M)
    (he : ∀ x, Good L C x → v x = a x) :
    |(𝔼 x, f x (v x)) - (𝔼 x, f x (a x))| ≤ 2 * (d * (2 * (1/2:ℝ)^p)) := by
  convert CountTails.apply_loss hL hs C f hf v a he using 6

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "obs" => HelperEntropy.Observation k

variable (T : Finset (Fin (dimension k)))

local notation "inside" => {i : Fin (dimension k) // i ∈ T} → Bool
local notation "I" => Label k T
local notation "tiny" => (1/2:ℝ)^k

local notation "L" => radix k T.card
local notation "join" => assemble k T
local notation "leak" d:arg => Fin d → ZMod (radix k T.card)

/-- The common linear part can be chosen from a low-word index,
except on the simultaneous count tail. -/
theorem project (l : I) {d : ℕ} {X : Ks → obs} (hx : X ∈ support (BinaryAux.draw k d)) :
    ∃ (C : Fin d → (inside)) (V : leak d → obs), ∀ x, Good L C x →
      X (join l x) = V (word L C x) := by
  obtain ⟨B,f,hf⟩ := JointCompression.project k d X hx
  let C := restrict k T ∘ B
  refine ⟨C,fun a ↦ f (InsideKey.restore k T B l (counts k T C (pick L C a))),?_⟩
  intro x h
  rw [hf,InsideKey.code]
  apply congrArg f
  apply congrArg (InsideKey.restore k T B l)
  funext j
  exact Fin.ext (CountTails.pick_eq h j).symm

theorem entry (g : Ks → ℝ) (h : (∑ s, g s ^ 2) ≤ 1) (s : Ks) : |g s| ≤ 1 := by
  have hv := (Finset.single_le_sum (f := fun i ↦ g i ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ s)).trans h
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem priced (l : I) {d : ℕ} (h : Fits k T d) (g : Ks → obs → ℝ)
    (hg : ∀ z, (∑ s, g s z ^ 2) ≤ 1) {X : Ks → obs} (hx : X ∈ support (BinaryAux.draw k d)) :
    (𝔼 x, |g (join l x) (X (join l x))|) ≤ fee k d + tiny := by
  obtain ⟨C,V,hv⟩ := project k T l hx
  let a := word L C
  have he := selection k a (fun y x ↦ g (join l x) (V y))
    (fun y ↦ square k T l (fun s ↦ g s (V y)) (hg _)) (capacity k T h)
  have hs : 2*Fintype.card (↥T)*exponent k ≤ L^2 := by
    rw [Fintype.card_coe]
    exact CountTails.capacity k T.card
  have hu := price_loss (NeZero.pos L) hs C
    (fun x z ↦ |g (join l x) z|)
    (fun x z ↦ by rw [abs_abs]; exact entry k _ (hg z) (join l x))
    (fun x ↦ X (join l x)) (fun x ↦ V (a x)) hv
  have hh := (sub_le_iff_le_add.mp (abs_le.mp hu).2).trans (add_le_add le_rfl he)
  exact hh

theorem bound (l : I) {d : ℕ} (h : Fits k T d) (g : Ks → obs → ℝ)
    (hg : ∀ z, (∑ s, g s z ^ 2) ≤ 1)
    (v : Ks → ℝ) (he : ∀ s, v s = expectation (BinaryAux.draw k d) (fun X ↦ g s (X s))) :
    (𝔼 x, |v (join l x)|) ≤ fee k d + tiny := by
  simp_rw [he]
  exact convex (BinaryAux.draw k d) (fun X x ↦ g (join l x) (X (join l x)))
    (fun _ hx ↦ priced k T l h g hg hx)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalReserve
