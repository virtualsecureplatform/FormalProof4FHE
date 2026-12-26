import FormalProof4FHE.LWE.GSWOneCircularParityGridForms

/-! # A symmetric integer correction shared across all gadget levels -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeBalance (sign sign_sq sign_xor walk)
open NativeShort (ratio)
open Parity (combine flipBy)

/-! ## Lifting the parity representation to integer coefficients -/

section

variable {n d r : ℕ} {R : Type} [CommRing R]
local notation "Key" => Bits n

theorem cast_bit (x : Bool) : ((val x : ℤ) : R) = val x := by
  cases x <;> simp [val]

theorem cast_dot (s : Key) (a : Fin n → ℤ) :
    ((binaryEmbed s ⬝ᵥ a : ℤ) : R) = binaryEmbed s ⬝ᵥ (fun i ↦ (a i : R)) := by
  simp [dotProduct,binaryEmbed,apply_ite]

theorem lift_integer (P : Key → Prop) (f : Key → ℤ)
    (hf : Fits P (fun s ↦ (f s : ZMod (2^r)))) :
    ∃ e : Key → ℤ, Fits P (fun s ↦ f s - 2^r * e s) := by
  obtain ⟨a,b,ha⟩ := hf
  let A := fun i ↦ ((a i).val : ℤ)
  let B := (b.val : ℤ)
  have hs (s : Key) : ∃ y : ℤ, P s → f s - (binaryEmbed s ⬝ᵥ A + B) = 2^r * y := by
    by_cases h : P s
    · have hd : ((2^r : ℕ) : ℤ) ∣ f s - (binaryEmbed s ⬝ᵥ A + B) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub,Int.cast_add,cast_dot,A,B,Int.cast_natCast,ZMod.natCast_zmod_val,
          ha s h,sub_self]
      obtain ⟨y,hy⟩ := hd
      exact ⟨y,fun _ ↦ by simpa using hy⟩
    exact ⟨0,fun hh ↦ (h hh).elim⟩
  choose e he using hs
  refine ⟨e,A,B,?_⟩
  intro s h
  linarith only [he s h]

theorem fits_cast (P : Key → Prop) (f : Key → ℤ) (h : Fits P f) :
    Fits P (fun s ↦ (f s : R)) := by
  obtain ⟨a,b,ha⟩ := h
  exact ⟨fun i ↦ (a i : R),b,fun s hs ↦ by simp only [ha s hs,Int.cast_add,cast_dot]⟩

theorem correction (ι : Layout n d r) (l : Key) (i j : Fin n) :
    ∃ e : Key → ℤ, Fits (belongs ι l)
      (fun s ↦ 2 * ((val (s i) : ℤ) * val (s j)) - 2^r * e s) := by
  apply lift_integer
  simp only [Int.cast_mul,Int.cast_ofNat,cast_bit]
  exact product ι l (by exact_mod_cast ZMod.natCast_self (2^r)) i j

/-- One symmetric integer lift works simultaneously for all ordered pairs. -/
theorem symmetric {a : ℕ} (ι : Layout n d (a+2)) (l : Key) :
    ∃ E : Key → Fin n → Fin n → R, (∀ s i j, E s i j = E s j i) ∧
      ∀ i j, Fits (belongs ι l)
        (fun s ↦ 2 * (val (s i) * val (s j) - 2 * (2^a * E s i j))) := by
  choose e he using correction ι l
  refine ⟨fun s i j ↦ (e (min i j) (max i j) s : R),?_,?_⟩
  · intro s i j
    simp only [min_comm i j,max_comm i j]
  intro i j
  refine (fits_cast (R := R) _ _ (he (min i j) (max i j))).congr ?_
  intro s _
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,cast_bit]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
    ring
  · rw [min_eq_right h,max_eq_left h]
    ring

end

/-! ## Affine translation of the high levels after one symmetric correction -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeHints (reference address relevant expose upperPart body observeBody penalty)
open NativeCarry (shift each even_weight cancel)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank levelRow Index gadgetBlock)
open GSWQuadraticPreimageGSW
open NativeShort (price)
open NativeHints (translated translate_body as_message)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "RingK" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "T" => (@Finset.univ (Fin (dimension k)) _)
local notation "Table" => Fin (dimension k) → Fin (dimension k) → ZMod (modulus k)
variable {d a : ℕ} (ι : Layout (dimension k) d (a+2))

noncomputable def turn (l s : Ks) : Table :=
  fun i j ↦ (2:RingK)^a * (symmetric (R := RingK) ι l).choose s i j

theorem turn_symm (l s : Ks) : NativeCarry.Symmetric k (turn k ι l s) := by
  intro i j
  exact congrArg ((2:RingK)^a * ·) ((symmetric (R := RingK) ι l).choose_spec.1 s i j)

noncomputable def corrected (l s : Ks) : Body :=
  upperPart k T s - shift k T (turn k ι l s)

theorem corrected_pair (l s : Ks) (i j : Fin N) (ℓ : Fin Wg) (hne : i ≠ j) :
    corrected k ι l s (levelRow k (i,j.succ) ℓ) =
      if cutoff k ≤ ℓ.val then
        -((2:RingK)^ℓ.val) * (val (s i)*val (s j) - 2*turn k ι l s i j)
      else 0 := by
  erw [corrected,Pi.sub_apply,NativeHints.upper_pair k T _ _ _ _ (by simp) (by simp) hne,
    NativeCarry.pair]
  by_cases h : cutoff k ≤ ℓ.val
  · have he : relevant k T (i,j,ℓ) := ⟨by simp,by simp,hne,h⟩
    rw [ite_eq_left h,ite_eq_left he]
    cases hx : s i <;> cases hy : s j <;> simp [val,h]
    ring
  have he : ¬relevant k T (i,j,ℓ) := fun hr ↦ h hr.2.2.2
  simp [h,he]

theorem coefficients (hk : 2 ≤ k) (l : Ks) (c : Fin M) :
    Fits (belongs ι l) (fun s ↦ corrected k ι l s c) := by
  refine each k (P := fun j ↦ Fits (belongs ι l) (fun s ↦ corrected k ι l s j)) ?_ ?_ c
  · intro i
    apply (NativeXor.constant (0:RingK)).congr
    intro s _
    simp [corrected,NativeHints.upper_public,NativeCarry.public_zero]
  intro i ℓ
  by_cases h : NativeHints.internal k T i
  · obtain ⟨x,y⟩ := i
    cases y using Fin.cases with
    | zero => simp [NativeHints.internal] at h
    | succ y =>
      simp only [NativeHints.internal,Fin.cases_succ] at h
      simp_rw [corrected_pair k ι l _ x y ℓ h.2.2]
      by_cases he : cutoff k ≤ ℓ.val
      · simp only [ite_eq_left he]
        have ha := (symmetric (R := RingK) ι l).choose_spec.2 x y
        refine (ha.mul (-((2:RingK)^(ℓ.val-1)))).congr ?_
        intro s _
        rw [even_weight k hk he,mul_comm 2 (-((2:RingK)^(ℓ.val-1))),mul_assoc]
        rfl
      simp only [ite_eq_right he]
      exact NativeXor.constant _
  apply (NativeXor.constant (0:RingK)).congr
  intro s _
  erw [corrected,Pi.sub_apply,NativeHints.upper_elsewhere _ _ _ _ _ h,
    NativeCarry.elsewhere _ _ _ _ _ h,sub_zero]

noncomputable def model (l s : Ks) := body k T s + corrected k ι l s

theorem model_affine (hk : 2 ≤ k) :
    ∃ (A : Ks → Mask) (v : Ks → Body), ∀ l s : Ks, belongs ι l s →
      model k ι l s = binaryEmbed s ᵥ* A l + v l := by
  have hx (l : Ks) (c : Fin M) :
      ∃ (b : Fin N → RingK) (t : RingK), ∀ s : Ks, belongs ι l s →
        corrected k ι l s c = binaryEmbed s ⬝ᵥ b + t := coefficients k ι hk l c
  choose b v hb using hx
  let B := fun l ↦ Matrix.of (fun i c ↦ b l c i)
  refine ⟨fun l ↦ (gadgetBlock k * NativeHints.linear k T (NativeHints.record k T l)).transpose
    + B l,v,?_⟩
  intro l s hs
  have h : corrected k ι l s = binaryEmbed s ᵥ* B l + v l := by
    ext c
    exact hb l c s hs
  have he : NativeHints.record k T l = NativeHints.record k T s := by
    funext j
    have hj := j.property
    simp at hj
  dsimp only
  rw [model,h,he,vecMul_add,vecMul_transpose,body,NativeHints.proxy,mulVec_mulVec,add_assoc]

end

end FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
