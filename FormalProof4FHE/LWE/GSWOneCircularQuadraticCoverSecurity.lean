import FormalProof4FHE.LWE.GSWOneCircularQuadraticApproximationSecurity

/-! # Approximate invariance on a dense class of linked shifts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticCover
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open QuadraticEnergy (centered origin energy)
open QuadraticKernel (Coefficients normSq Fits Approximable)
open ResponseEnergy (rate)
open ResponseRank (translates)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Density of a large class of approximately equivalent shifts -/

section

variable {G : Type} [Fintype G] [Nonempty G]

noncomputable def density (T : Finset G) (w : G) : ℝ :=
  if w ∈ T then (Fintype.card G:ℝ) / T.card else 0

theorem integrate (T : Finset G) (f : G → ℝ) :
    (𝔼 w, density T w * f w) = 𝔼 w ∈ T, f w := by
  rw [Fintype.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card]
  simp only [density,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum]
  have hc : (Fintype.card G:ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ hc]

theorem norm (T : Finset G) (r : ℕ) (h : Fintype.card G ≤ r*T.card) :
    (𝔼 w, (density T w)^2) ≤ r := by
  have hp : 0 < T.card := by
    have hG := Fintype.card_pos (α := G)
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h
    omega
  have ht : T.Nonempty := Finset.card_pos.mp hp
  simp only [sq,integrate]
  have he : (𝔼 w ∈ T, density T w) = (Fintype.card G:ℝ) / T.card := by
    conv_rhs => rw [← Finset.expect_const ht ((Fintype.card G:ℝ) / T.card)]
    exact Finset.expect_congr rfl fun w hw ↦ by rw [density,ite_eq_left hw]
  rw [he,div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem large {L : Type} [Fintype L] (f : G → L) :
    ∃ x : G, Fintype.card G ≤ Fintype.card L * (Finset.univ.filter fun w ↦ f w = f x).card := by
  let T := fun z ↦ Finset.univ.filter fun w ↦ f w = z
  have : Nonempty L := Nonempty.map f inferInstance
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ (fun z ↦ (T z).card) Finset.univ_nonempty
  have he : (∑ z, (T z).card) = Fintype.card G := by
    simpa only [T,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ] using
      Finset.sum_fiberwise Finset.univ f (fun _ ↦ (1:ℕ))
  have ha : Fintype.card G ≤ Fintype.card L * (T z).card := by
    rw [← he]
    simpa only [Finset.sum_const,smul_eq_mul,Finset.card_univ] using
      (Finset.sum_le_sum (s := Finset.univ) (fun y hy ↦ hz y hy))
  have hp : 0 < (T z).card := Nat.pos_of_ne_zero fun h ↦ by
    rw [h,mul_zero] at ha
    exact (Fintype.card_pos (α := G)).not_ge ha
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  exact ⟨x,by rw [(Finset.mem_filter.mp hx).2]; exact ha⟩

end

theorem period {X : Type} [Fintype X] [AddCommGroup X]
    {Y : Type} [AddCommGroup Y] (H : X →+ Y) (g : Y → ℝ)
    {L : Type} [Fintype L] (f : X → L) {δ : ℝ}
    (h : ∀ w v, f w = f v → ∀ y, |g (y+H w)-g (y+H v)| ≤ δ) :
    ∃ p : X → ℝ, (𝔼 w, (p w)^2) ≤ Fintype.card L ∧
      ∀ y, |g y - 𝔼 w, p w * g (y+H w)| ≤ δ := by
  obtain ⟨x,hx⟩ := large f
  let T := Finset.univ.filter fun w ↦ f (x+w) = f x
  have he : T.card = (Finset.univ.filter fun w ↦ f w = f x).card := by
    apply Finset.card_bij (fun w _ ↦ x+w)
    · exact fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
    · exact fun _ _ _ _ hh ↦ add_left_cancel hh
    intro w hw
    refine ⟨w-x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,add_sub_cancel x w⟩
    rw [add_sub_cancel]
    exact (Finset.mem_filter.mp hw).2
  rw [← he] at hx
  have ht : T.Nonempty := ⟨0,by simp [T]⟩
  refine ⟨density T,norm T _ hx,fun y ↦ ?_⟩
  rw [integrate]
  conv_lhs => arg 1; lhs; rw [← Finset.expect_const ht (g y)]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le ht fun w hw ↦ ?_)
  have hh := h x (x+w) (Finset.mem_filter.mp hw).2.symm (y-H x)
  rwa [map_add,sub_add_cancel,← add_assoc,sub_add_cancel] at hh

/-! ## Polynomial covers of the shifts at arbitrary accuracy -/

section

variable (k : ℕ)
local notation "Mask" => PlantedMasks.Mask k
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "offer" => ViewObserver k
local notation "Adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "Coeff" => QuadraticKernel.Coefficients k

/-- Bound the mean number of classes and the mean uniform error over complete masks. -/
def Cover (d : offer) (r : ℕ) (δ : ℝ) :=
  ∃ (size : Mask → ℕ) (e : Mask → ℝ), (𝔼 A, (size A:ℝ)) ≤ r ∧ (𝔼 A, e A) ≤ δ ∧
    ∀ A, ∃ f : (Slot) → Fin (size A), ∀ w v, f w = f v →
      ∀ y, |rate k d A (y+embed k w) - rate k d A (y+embed k v)| ≤ e A

theorem fit (d : offer) (r : ℕ) (δ : ℝ) (h : Cover k d r δ) :
    ∃ p : Coeff, normSq k p ≤ r ∧ Fits k d p δ := by
  obtain ⟨B,e,hB,he,h⟩ := h
  choose f hf using h
  choose p hp hh using fun A ↦ period (embed k) (rate k d A) (f A) (hf A)
  simp only [Fintype.card_fin] at hp
  exact ⟨p,(Finset.expect_le_expect fun A _ ↦ hp A).trans hB,e,he,hh⟩

theorem available (d : offer) (r : ℕ) (δ : ℝ) :
    ∃ p : Coeff, Cover k d r δ → normSq k p ≤ r ∧ Fits k d p δ := by
  by_cases h : Cover k d r δ
  · obtain ⟨p,hp⟩ := fit k d r δ h
    exact ⟨p,fun _ ↦ hp⟩
  exact ⟨0,fun hh ↦ (h hh).elim⟩

/-- Require a polynomial cover at every inverse-polynomial accuracy. -/
def Compact (d : ∀ i, ViewObserver i) :=
  ∀ a : ℕ, ∃ B : Polynomial ℕ, ∀ᶠ i in atTop, Cover i (d i) (B.eval i) (QuadraticKernel.error a i)

theorem criterion (d : ∀ i, ViewObserver i) (h : Compact d) : Approximable d := by
  intro a
  obtain ⟨B,hB⟩ := h a
  choose p hp using fun i ↦ available i (d i) (B.eval i) (QuadraticKernel.error a i)
  exact ⟨B,p,hB.mono fun i hi ↦ hp i hi⟩

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (hr : Compact d) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) :=
  QuadraticKernel.original hl P d hd (criterion d hr)

theorem fixed (d : offer) (r : ℕ) (δ : ℝ)
    (h : ∀ A, ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ r ∧
      ∃ f : (Slot) → L, ∀ w v, f w = f v → ∀ y,
        |rate k d A (y+embed k w) - rate k d A (y+embed k v)| ≤ δ) :
    Cover k d r δ := by
  refine ⟨fun _ ↦ r,fun _ ↦ δ,(Fintype.expect_const _).le,(Fintype.expect_const _).le,fun A ↦ ?_⟩
  obtain ⟨L,hL,hc,f,hf⟩ := h A
  let j := (Fintype.equivFin L).toEmbedding.trans (Fin.castLEEmb hc)
  exact ⟨j ∘ f,fun w v hh ↦ hf w v (j.injective hh)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticCover
