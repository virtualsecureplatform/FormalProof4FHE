import FormalProof4FHE.LWE.GSWOneCircularNativeCarryPolar

/-! # Representing the corrected table by an affine translation -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCarry
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeXor (Layout Label pad record anchor parity code Fits val same)
open NativeHints (reference address relevant expose upperPart body observeBody penalty)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank levelRow Index)
open GSWQuadraticPreimageGSW

/-! ## One signed correction per pair, shared across levels -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
variable {d : ℕ} (ι : Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))
local notation "Table" => Fin (dimension k) → Fin (dimension k) → ZMod (modulus k)

def shift (E : Table) : Body := fun c ↦
  match address k c with
  | none => 0
  | some a =>
    if relevant k T a then -((2:R)^a.2.2.val)*(2*E a.1 a.2.1)
    else 0

theorem public_zero (E : Table) (i : Fin pub) : shift k T E (row i) = 0 := by
  simp [shift,NativeHints.address_public]

theorem linear (E : Table) (i : Fin N) (ℓ : Fin Wg) :
    shift k T E (levelRow k (i,0) ℓ) = 0 := by
  simp [shift,NativeHints.address_body]

theorem pair (E : Table) (i j : Fin N) (ℓ : Fin Wg) :
    shift k T E (levelRow k (i,j.succ) ℓ) =
      if relevant k T (i,j,ℓ) then -((2:R)^ℓ.val)*(2*E i j) else 0 := by
  simp only [shift,NativeHints.address_pair]

theorem elsewhere (E : Table) (i : Index k) (ℓ : Fin Wg)
    (h : ¬NativeHints.internal k T i) :
    shift k T E (levelRow k i ℓ) = 0 := by
  obtain ⟨x,y⟩ := i
  cases y using Fin.cases with
  | zero => exact linear k T E x ℓ
  | succ y =>
    rw [pair]
    simp only [NativeHints.internal,Fin.cases_succ] at h
    exact ite_eq_right (fun he ↦ h ⟨he.1,he.2.1,he.2.2.1⟩)

theorem each {P : Fin M → Prop}
    (hu : ∀ i : Fin pub, P (row i))
    (hv : ∀ (i : Index k) (ℓ : Fin Wg), P (levelRow k i ℓ)) (c : Fin M) : P c := by
  unfold count errorCount at c
  refine Fin.addCases (fun a ↦ hu a) (fun u ↦ ?_) c
  let a := selfKeyPosition N Wg u
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = u := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  have hz := hv (a.1,a.2.1) a.2.2
  rw [levelRow,he] at hz
  exact hz

theorem even_weight (hk : 2 ≤ k) {ℓ : ℕ} (h : cutoff k ≤ ℓ) :
    -((2:R)^ℓ) = 2 * (-((2:R)^(ℓ-1))) := by
  have h₀ : 1 ≤ cutoff k := by unfold cutoff scale; rw [Nat.le_sub_iff_add_le] <;> nlinarith
  rw [mul_neg,← pow_succ',Nat.sub_add_cancel (h₀.trans h)]

end

/-! ## Affine coefficients for the corrected table -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
variable {d : ℕ} (ι : Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

noncomputable def corrected (s : Ks) : Body :=
  upperPart k T s - shift k T (turn ι s)

theorem corrected_pair (s : Ks) (i j : Fin N) (ℓ : Fin Wg)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    corrected k ι T s (levelRow k (i,j.succ) ℓ) =
      if cutoff k ≤ ℓ.val then
        -((2:R)^ℓ.val) * (val (s i)*val (s j) - 2*turn ι s i j)
      else 0 := by
  erw [corrected,Pi.sub_apply,NativeHints.upper_pair k T _ _ _ _ hi hj hne,pair]
  by_cases h : cutoff k ≤ ℓ.val
  · have he : relevant k T (i,j,ℓ) := ⟨hi,hj,hne,h⟩
    rw [ite_eq_left h,ite_eq_left he]
    cases hx : s i <;> cases hy : s j <;> simp [val,h]
    ring
  have he : ¬relevant k T (i,j,ℓ) := fun hr ↦ h hr.2.2.2
  simp [h,he]

theorem coefficients (hk : 2 ≤ k) (l : Label ι) (c : Fin M) :
    Fits (same ι l) (fun s ↦ corrected k ι T s c) := by
  refine each k (P := fun j ↦ Fits (same ι l) (fun s ↦ corrected k ι T s j)) ?_ ?_ c
  · intro i
    apply (NativeXor.constant (0:R)).congr
    intro s _
    simp [corrected,NativeHints.upper_public,public_zero]
  intro i ℓ
  by_cases h : NativeHints.internal k T i
  · obtain ⟨x,y⟩ := i
    cases y using Fin.cases with
    | zero => simp [NativeHints.internal] at h
    | succ y =>
      simp only [NativeHints.internal,Fin.cases_succ] at h
      simp_rw [corrected_pair k ι T _ x y ℓ h.1 h.2.1 h.2.2]
      by_cases he : cutoff k ≤ ℓ.val
      · simp only [ite_eq_left he]
        exact affine_pair ι l _ _ (even_weight k hk he) x y
      simp only [ite_eq_right he]
      exact NativeXor.constant _
  apply (NativeXor.constant (0:R)).congr
  intro s _
  erw [corrected,Pi.sub_apply,NativeHints.upper_elsewhere _ _ _ _ _ h,elsewhere _ _ _ _ _ h,sub_zero]

theorem affine (hk : 2 ≤ k) :
    ∃ (A : Label ι → Mask) (v : Label ι → Body), ∀ s : Ks,
      corrected k ι T s = binaryEmbed s ᵥ* A (record ι s) + v (record ι s) := by
  have hx (l : Label ι) (c : Fin M) :
      ∃ (a : Fin N → R) (t : R), ∀ s : Ks, record ι s = l →
        corrected k ι T s c = binaryEmbed s ⬝ᵥ a + t := coefficients k ι T hk l c
  choose a v ha using hx
  refine ⟨fun l ↦ Matrix.of (fun i c ↦ a l c i),v,?_⟩
  intro s
  ext c
  exact ha (record ι s) c s rfl

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock)

noncomputable def exterior (l : Label ι) : NativeHints.Label k T := fun j ↦ pad ι l j.val

theorem exterior_eq (hT : ∀ p, ι p ∈ T) (s : Ks) :
    exterior k ι T (record ι s) = NativeHints.record k T s := by
  funext j
  have hj : j.val ∉ Set.range ι := by
    rintro ⟨p,hp⟩
    exact Finset.mem_compl.mp j.property (hp ▸ hT p)
  exact NativeXor.known ι _ s rfl _ hj

noncomputable def model (s : Ks) := body k T s + corrected k ι T s

theorem model_affine (hk : 2 ≤ k) (hT : ∀ p, ι p ∈ T) :
    ∃ (A : Label ι → Mask) (v : Label ι → Body), ∀ s : Ks,
      model k ι T s = binaryEmbed s ᵥ* A (record ι s) + v (record ι s) := by
  obtain ⟨A,v,h⟩ := affine k ι T hk
  refine ⟨fun l ↦ (gadgetBlock k * NativeHints.linear k T (exterior k ι T l)).transpose + A l,v,?_⟩
  intro s
  dsimp only
  rw [model,h,exterior_eq k ι T hT,vecMul_add,vecMul_transpose,body,NativeHints.proxy,
    mulVec_mulVec,add_assoc]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCarry
