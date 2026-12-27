import FormalProof4FHE.LWE.GSWOneCircularFiberPlantCost

/-! # A single mask-row change with identical responses -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SameResponse
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open HelperEntropy (Projection Image Base Observation displacement charge)
open LeftoverHash (binarySubsetSum)
open PlantedMasks (pulse blend blend_energy)
open HelperEntropy (modulus_split expand perturb compressed padding)
open NativePublic (offset rowMask row_phase)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse (support_mono)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open ProjectionFibers (opposite halves)
open HelperEntropy (force)
open SimultaneousKeys (seeds generate joint actual shift)
open OppositePlant (plant planted)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open HelperEntropy (resample resample_first resample_square resample_le has_point)
open ZeroResponse (zeros projected conditional adjustment)
open HelperEntropy (resample_const)

/-! ## Selecting a row that is inactive for the second secret -/

section

variable {n : ℕ}
local notation "X" => Bits n

def negate (n : ℕ) : Equiv.Perm (Bits n) where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; exact Bool.not_not _
  right_inv s := by funext i; exact Bool.not_not _

def active (s : X) : Finset (Fin n) := Finset.univ.filter fun i ↦ s i = true

def choose (p : Fin n) (s : X) : Fin n :=
  if h : (active s).Nonempty then (active s).min' h else p

def tag (p : Fin n) (s : X) := (choose p s,s (choose p s))

theorem off (p : Fin n) (s : X) (h : s (choose p s) = false) : ∀ i, s i = false := by
  intro i
  by_contra hi
  have hh : (active s).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,by cases hs : s i <;> simp_all⟩⟩
  rw [choose,dite_eq_left hh] at h
  have ha := (Finset.mem_filter.mp ((active s).min'_mem hh)).2
  exact Bool.false_ne_true (h.symm.trans ha)

theorem opposite (p : Fin n) (s y : X) (h : tag p s = tag p y) :
    negate n y (choose p s) ≠ s (choose p s) := by
  have he : choose p s = choose p y := congrArg Prod.fst h
  have hh : s (choose p s) = y (choose p y) := congrArg Prod.snd h
  rw [← he] at hh
  change (!(y (choose p s))) ≠ _
  rw [hh]
  simp

end

/-! ## The shift has zero response for every source, including the all-zero key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "bits" => NativeAux.bits k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "p₀" => ZeroResponse.first k
local notation "flip" => negate (dimension k)
local notation "key" => choose (ZeroResponse.first k)
local notation "classOf" => tag (ZeroResponse.first k)

theorem zero_signal (s : Ks) (hs : ∀ i, s i = false) : sig s = 0 := by
  funext j
  unfold StoredParity.signal GSWBinaryRandomization.signal
  cases GSWMixedStoredView.shape (native k) N pub j <;>
    simp [GSWBinaryRandomization.monomialValue,binaryEmbed,hs]

theorem no_response (s : Ks) : (shift k s (key s)).2 = 0 := by
  by_cases h : s (key s) = false
  · have hs := zero_signal k s (off p₀ s h)
    simp [SimultaneousKeys.shift,NativePublic.offset,SimultaneousKeys.delta,h,hs]
  simp [SimultaneousKeys.shift,NativePublic.offset,Bool.eq_true_of_not_eq_false h]

theorem row (s : Ks) :
    adjustment k s (key s) = rowMask (key s) (-(sig s)) := by
  by_cases h : s (key s) = false
  · have hs := zero_signal k s (off p₀ s h)
    simp [ZeroResponse.adjustment,SimultaneousKeys.shift,NativePublic.offset,
      SimultaneousKeys.delta,h,hs]
  simp [ZeroResponse.adjustment,SimultaneousKeys.shift,NativePublic.offset,
    SimultaneousKeys.delta,Bool.eq_true_of_not_eq_false h]

theorem inactive (s y : Ks) (h : classOf s = classOf y) :
    binaryEmbed (flip y) ᵥ* adjustment k s (key s) = 0 := by
  exact (SimultaneousKeys.target k s (flip y) (key s)
    (opposite p₀ s y h)).symm.trans (no_response k s)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem fits : ∀ᶠ i in atTop,
    Fintype.card (Fin (dimension i) × Bool) ≤ 2^OppositePlant.allowance i := by
  filter_upwards [eventually_polynomial_lt (size * 2),HelperEntropy.half_space] with i hi ht
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  simp only [Polynomial.eval_mul,size_eq,Polynomial.eval_ofNat] at hi
  refine hi.le.trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold OppositePlant.allowance NativeAux.bits
  rw [dim_formula i]
  omega

end

/-! ## A coupling in which every response stays fixed -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "m" => count (atRoot k) + count (atRoot k)
local notation "Pmat" => HelperEntropy.Projection k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (HelperEntropy.padding k))
local notation "Toss" => Recycle.Coins (count (atRoot k) + count (atRoot k)) (count k)
local notation "Err" => Matrix (Fin N) (Fin (m)) (ZMod (modulus (atRoot k)))
local notation "Seed" => (Low) × (Toss) × Base k × (Err)
local notation "Dtest" => ViewObserver k
local notation "flip" => negate (dimension k)
local notation "key" => choose (ZeroResponse.first k)
local notation "classOf" => tag (ZeroResponse.first k)

def offsetRow (s : Ks) (u : Bool) : Mask :=
  if u then adjustment k s (key s) else 0

def display (s y : Ks) (u : Bool) (C : Pmat) (x : Seed) (e : Y) : Obs :=
  let A := ZeroResponse.mask k (plant k s (flip y) C) x
  (A + offsetRow k s u,binaryEmbed (flip y) ᵥ* A + e)

theorem equal_response (s y : Ks) (C : Pmat) (x : Seed) (e : Y) :
    (display k s y true C x e).2 = (display k s y false C x e).2 := rfl

theorem one_row (s y : Ks) (C : Pmat) (x : Seed) (e : Y) :
    display k s y true C x e = display k s y false C x e +
      (rowMask (key s) (-(sig s)),0) := by
  simp [display,offsetRow,row,Prod.mk_add_mk]

theorem stored (s y : Ks) (h : classOf s = classOf y) (u : Bool) (C : Pmat) :
    zeros k (flip y) (offsetRow k s u) (plant k s (flip y) C) =
      (do
        let x ← seeds k
        let e ← Noise
        return save (display k s y u C x e)) := by
  have hz : binaryEmbed (flip y) ᵥ* offsetRow k s u = 0 := by
    cases u <;> simp [offsetRow,inactive k s y h]
  simp only [ZeroResponse.zeros,display,vecMul_add,hz,add_zero]

noncomputable def game (u : Bool) (D : Dtest) :=
  resample classOf (fun s y ↦ conditional k s (flip y) (offsetRow k s u) D)

noncomputable def gap (D : Dtest) := |game k true D - game k false D|

theorem bound {F G : Ks → Ks → Pmat → ℝ} (δ : ℝ)
    (h : ∀ s y, classOf s = classOf y → ∀ C, |F s y C - G s y C| ≤ δ) :
    |resample classOf (fun s y ↦ 𝔼 C, F s y C) -
      resample classOf (fun s y ↦ 𝔼 C, G s y C)| ≤ δ := by
  refine (FiberPlant.abs_gap _ _ _).trans (le_trans
    (resample_le (h := fun _ _ ↦ δ) fun s y he ↦ ?_) (resample_const _ δ).le)
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    (fun C _ ↦ h s y he C))

end

end FormalProof4FHE.LWE.GSWOneCircular.SameResponse
