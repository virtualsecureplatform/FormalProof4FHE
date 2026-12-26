import FormalProof4FHE.LWE.GSWOneCircularControlSlotsSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeMirrorGadget

/-! # One synchronized mask shift per active owner -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open ControlSlots (Single slopes affine)

/-! ## Free bits among uniformly and independently masked coordinates -/

section

variable {n l u : ℕ}
local notation "K" => Bits n
local notation "Pool" => Fin l ↪ Fin n
local notation "Tickets" => Bits u
local notation "Patch" => Fin u ↪ Fin n

noncomputable def assign (e : Patch) (s : K) (x : Tickets) : K :=
  Function.extend e x s

theorem assign_at (e : Patch) (s : K) (x : Tickets) (i : Fin u) :
    assign e s x (e i) = x i := e.injective.extend_apply x s i

theorem assign_out (e : Patch) (s : K) (x : Tickets) (j : Fin n) (h : j ∉ Set.range e) :
    assign e s x j = s j := Function.extend_apply' _ _ _ h

theorem bit (e : Patch) (s : K) (j : Fin n) : Single (fun x ↦ assign e s x j) := by
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    exact Or.inr ⟨i,fun x y h ↦ by simp only [assign_at,h]⟩
  exact Or.inl fun x y ↦ by simp only [assign_out e s _ j h]

theorem assign_uniform (e : Patch) (F : K → ℝ) :
    (𝔼 s, 𝔼 x, F (assign e s x)) = 𝔼 s, F s := by
  let z := fun x ↦ assign e (fun _ ↦ false) x
  have he (s : K) (x : Tickets) :
      assign e s (Parity.flipBy (s ∘ e) x) = Parity.flipBy (z x) s := by
    funext j
    change assign e s (Parity.combine (s ∘ e) x) j = Parity.combine (z x) s j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      simp [z,assign_at,Parity.combine,Bool.xor_comm]
    simp [z,Parity.combine,assign_out e _ _ j h]
  have hr (s : K) : (𝔼 x, F (Parity.flipBy (z x) s)) = 𝔼 x, F (assign e s x) :=
    Fintype.expect_equiv (Parity.flipBy (s ∘ e)) _ _ fun x ↦ congrArg F (he s x).symm
  simp only [← hr]
  rw [Finset.expect_comm]
  exact NativeWord.same_mean (fun x ↦ Fintype.expect_equiv (Parity.flipBy (z x)) _ F
    fun _ ↦ rfl)

def coins (L : Pool) (y : Bits l) (s : K) : Bits l :=
  Parity.combine (s ∘ L) y

theorem coins_at (L : Pool) (y : Bits l) (s : K) (i : Fin l) :
    coins L y s i = (s (L i) ^^ y i) := rfl

theorem coins_uniform (L : Pool) (F : K → Bits l → ℝ) :
    (𝔼 s, 𝔼 r, F s r) = 𝔼 y, 𝔼 s, F s (coins L y s) := by
  rw [Finset.expect_comm (f := fun y s ↦ F s (coins L y s))]
  symm
  exact Finset.expect_congr rfl fun s _ ↦
    Fintype.expect_equiv (Parity.flipBy (s ∘ L)) _ _ fun _ ↦ rfl

end

/-! ## One mask word per internal target, with all responses unchanged -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "Body" => Affine.Body k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Q" => StoredParity.signal (native k) pub
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Mask" => PlantedMasks.Mask k
local notation "R" => ZMod (modulus k)
local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

/-- Only reciprocal cross terms inside the selected set need masks. -/
noncomputable def line (L : Pool) (r : Coins) (i : Entry) (v : Fin (N+1))
    (d : Fin Wg) : Entry → R :=
  Fin.cases 0 (fun j ↦ Pi.single j
    (if i ≠ j ∧ j ∈ Set.range L ∧ assign L (fun _ ↦ false) r i then
      (2:R)^d.val else 0)) v

noncomputable def stamp (L : Pool) (r : Coins) : Mask :=
  fun a ↦ Fin.addCases (fun _ ↦ 0) (fun c ↦
    let t := selfKeyPosition N Wg c
    line k L r t.1 t.2.1 t.2.2 a)

theorem stamp_public (L : Pool) (r : Coins) (i : Fin pub) (a : Entry) :
    stamp k L r a (row i) = 0 := by
  simp [stamp,publicColumn]

theorem stamp_level (L : Pool) (r : Coins) (i : Index k) (d : Fin Wg) (a : Entry) :
    stamp k L r a (levelRow k i d) = line k L r i.1 i.2 d a := by
  unfold stamp levelRow
  erw [Fin.addCases_right]
  simp only [selfKeyPosition_selfKeyColumn]

theorem stamp_body (L : Pool) (r : Coins) (i a : Entry) (d : Fin Wg) :
    stamp k L r a (levelRow k (i,0) d) = 0 := by
  rw [stamp_level]
  simp [line]

theorem stamp_pair (L : Pool) (r : Coins) (i j a : Entry) (d : Fin Wg) :
    stamp k L r a (levelRow k (i,j.succ) d) =
      if a = j ∧ i ≠ j ∧ j ∈ Set.range L ∧ assign L (fun _ ↦ false) r i then
        (2:R)^d.val else 0 := by
  rw [stamp_level]
  by_cases ha : a = j
  · subst a
    simp [line]
  simp [line,ha]

theorem stamp_out (L : Pool) (r : Coins) (i : Index k) (d : Fin Wg) (a : Entry)
    (hi : i.1 ∉ Set.range L) : stamp k L r a (levelRow k i d) = 0 := by
  obtain ⟨t,v⟩ := i
  cases v using Fin.cases
  · exact stamp_body k L r t a d
  next j =>
    change t ∉ Set.range L at hi
    simp [stamp_pair,assign_out _ _ _ _ hi]

noncomputable def phase (L : Pool) (s : Ks) (r : Coins) : Body :=
  Q s - binaryEmbed s ᵥ* stamp k L r

theorem phase_public (L : Pool) (s : Ks) (r : Coins) (i : Fin pub) :
    phase k L s r (row i) = 0 := by
  simp [phase,← signal_product,at_public,vecMul,dotProduct,stamp_public]

theorem phase_body (L : Pool) (s : Ks) (r : Coins) (i : Entry) (d : Fin Wg) :
    phase k L s r (levelRow k (i,0) d) = (2:R)^d.val * binaryEmbed s i := by
  unfold phase
  erw [Pi.sub_apply,← signal_product,at_level]
  simp [product,Worst.PublicRelation.Lifted.factor,vecMul,dotProduct,stamp_body,binaryEmbed]

theorem phase_pair (L : Pool) (s : Ks) (r : Coins) (i j : Entry) (d : Fin Wg) :
    phase k L s r (levelRow k (i,j.succ) d) =
      -((2:R)^d.val) * (binaryEmbed s j *
        (binaryEmbed s i + if i ≠ j ∧ j ∈ Set.range L then
          binaryEmbed (assign L (fun _ ↦ false) r) i else 0)) := by
  unfold phase
  erw [Pi.sub_apply,← signal_product,at_level]
  have he : (binaryEmbed s ᵥ* stamp k L r) (levelRow k (i,j.succ) d) =
      binaryEmbed s j *
        (if i ≠ j ∧ j ∈ Set.range L ∧ assign L (fun _ ↦ false) r i then (2:R)^d.val else 0) := by
    change (∑ a, binaryEmbed s a * stamp k L r a (levelRow k (i,j.succ) d)) = _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [stamp_pair]
    intro a _ ha
    simp [stamp_pair,ha]
  rw [he]
  simp only [product,Worst.PublicRelation.Lifted.factor,Fin.cases_succ,binaryEmbed,
    Fin.succ_ne_zero,Bool.and_eq_true]
  simp only [← and_assoc]
  split_ifs <;> first | ring1 | simp_all

end

/-! ## Cancellation when the coin differs from the owner bit -/

section

variable {n l u : ℕ}
local notation "K" => Bits n
local notation "Pool" => Fin l ↪ Fin n
local notation "Which" => Fin u ↪ Fin l
local notation "Tickets" => Bits u

theorem single_of {α β : Type} {f : Tickets → α} {h : Tickets → β}
    (hf : Single f) (hh : ∀ x y, f x = f y → h x = h y) : Single h := by
  rcases hf with he | ⟨i,hi⟩
  · exact Or.inl fun x y ↦ hh x y (he x y)
  exact Or.inr ⟨i,fun x y h ↦ hh x y (hi x y h)⟩

theorem coins_eq (L : Pool) (y : Bits l) (i : Fin n) (s t : K) (h : s i = t i) :
    assign L (fun _ ↦ false) (coins L y s) i = assign L (fun _ ↦ false) (coins L y t) i := by
  by_cases hi : i ∈ Set.range L
  · obtain ⟨j,rfl⟩ := hi
    simp only [assign_at,coins_at,h]
  simp only [assign_out L _ _ _ hi]

end

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "Ks" => Bits (dimension k)
local notation "Pool" => Fin l ↪ Fin (dimension k)
local notation "Which" => Fin u ↪ Fin l
local notation "Tickets" => Bits u

local notation "R" => ZMod (modulus k)
local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

noncomputable def mix (L : Pool) (y : Coins) (s : Ks) (i j : Entry) : R :=
  binaryEmbed s i + if i ≠ j ∧ j ∈ Set.range L then
    binaryEmbed (assign L (fun _ ↦ false) (coins L y s)) i else 0

theorem mix_eq (L : Pool) (y : Coins) (s t : Ks) (i j : Entry) (h : s i = t i) :
    mix k L y s i j = mix k L y t i j := by
  simp only [mix,binaryEmbed,h,coins_eq L y _ _ _ h]

theorem cancel (L : Pool) (y : Coins) (s : Ks) (i : Fin l) (j : Entry)
    (hi : y i = true) (hd : L i ≠ j) (hj : j ∈ Set.range L) :
    mix k L y s (L i) j = 1 := by
  simp only [mix,binaryEmbed,ite_eq_left (And.intro hd hj),assign_at,coins_at,hi]
  cases s (L i) <;> simp

theorem fixed (L : Pool) (y : Coins) (s : Ks) (a : Which)
    (ha : ∀ i, y (a i) = true) (i j : Entry) (hd : i ≠ j)
    (hj : j ∈ Set.range L) (x z : Tickets) :
    mix k L y (assign (a.trans L) s x) i j = mix k L y (assign (a.trans L) s z) i j := by
  by_cases hi : i ∈ Set.range (a.trans L)
  · obtain ⟨t,rfl⟩ := hi
    change L (a t) ≠ j at hd
    exact (cancel k L y _ _ _ (ha t) hd hj).trans (cancel k L y _ _ _ (ha t) hd hj).symm
  apply mix_eq
  rw [assign_out _ _ _ _ hi,assign_out _ _ _ _ hi]

end

/-! ## An affine phase for every column with the public rows retained -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "q" => modulus k
local notation "Body" => Affine.Body k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Pool" => Fin l ↪ Fin (dimension k)
local notation "Which" => Fin u ↪ Fin l
local notation "Tickets" => Bits u

local notation "R" => ZMod (modulus k)
local notation "Entry" => Fin (dimension k)
local notation "Pos" => Fin (count k)
local notation "Coins" => Bits l

noncomputable def signal (L : Pool) (y : Coins) (s : Ks) : Body :=
  phase k L s (coins L y s)

theorem signal_target (L : Pool) (y : Coins) (s : Ks) (i j : Entry) (d : Fin Wg) :
    signal k L y s (levelRow k (i,j.succ) d) =
      -((2:R)^d.val) * (binaryEmbed s j * mix k L y s i j) :=
  phase_pair k L s (coins L y s) i j d

theorem target (L : Pool) (y : Coins) (s : Ks) (a : Which) (ha : ∀ i, y (a i) = true)
    (i j : Entry) (d : Fin Wg) :
    Single (fun x ↦ signal k L y (assign (a.trans L) s x) (levelRow k (i,j.succ) d)) := by
  simp only [signal_target]
  by_cases hj : j ∈ Set.range L
  · refine single_of (bit (a.trans L) s j) (fun x z h ↦ ?_)
    have he : mix k L y (assign (a.trans L) s x) i j =
        mix k L y (assign (a.trans L) s z) i j := by
      by_cases hd : i = j
      · subst i
        exact mix_eq k L y _ _ j j h
      exact fixed k L y s a ha i j hd hj x z
    simp only [he,binaryEmbed,h]
  have ht : j ∉ Set.range (a.trans L) := by
    rintro ⟨t,rfl⟩
    exact hj ⟨a t,rfl⟩
  refine single_of (bit (a.trans L) s i) (fun x z h ↦ ?_)
  simp only [mix_eq k L y _ _ i j h,binaryEmbed,assign_out _ _ _ _ ht]

theorem local_signal (L : Pool) (y : Coins) (s : Ks) (a : Which)
    (ha : ∀ i, y (a i) = true) (j : Pos) :
    Single (fun x ↦ signal k L y (assign (a.trans L) s x) j) := by
  apply NativeOracle.columns k _ _ _ j
  · intro i
    left
    intro x z
    simp only [signal,phase_public]
  rintro ⟨i,v⟩ d
  cases v using Fin.cases
  · refine single_of (bit (a.trans L) s i) (fun x z h ↦ ?_)
    simp only [signal,phase_body,binaryEmbed,h]
  next t => exact target k L y s a ha i t d

theorem chart (L : Pool) (y : Coins) (s : Ks) (a : Which) (ha : ∀ i, y (a i) = true) :
    ∃ C : SecretCube.Chart N M u q, C.key = assign (a.trans L) s ∧
      C.slots = a.trans L ∧ C.shift = signal k L y ∘ C.key := by
  let e := a.trans L
  let t := assign e s
  let f := fun x ↦ (binaryEmbed (t x) : Entry → R)
  let v := signal k L y ∘ t
  let z : Tickets := fun _ ↦ false
  refine ⟨⟨t,v,e,fun x i ↦ assign_at e s x i,fun A ↦ slopes f * A + slopes v,
    fun A ↦ f z ᵥ* A + v z,?_⟩,rfl,rfl,rfl⟩
  intro A x
  have hf (j) : Single (fun x ↦ f x j) := by
    apply single_of (bit e s j)
    intro w r h
    simp only [f,t,binaryEmbed,h]
  have hv (j) : Single (fun x ↦ v x j) := local_signal k L y s a ha j
  change f x ᵥ* A + v x = _
  rw [affine f hf x,affine v hv x,add_vecMul,vecMul_vecMul,vecMul_add]
  unfold z
  abel

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
