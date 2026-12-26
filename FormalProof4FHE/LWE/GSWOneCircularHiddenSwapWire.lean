import FormalProof4FHE.LWE.GSWOneCircularHiddenSwapPath

/-! # Arbitrary rewiring and local exchanges in the original stored batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenSwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativePublic (run)
open NativeParity (accept)
open EntrySwap (applyMap apply_save)
open FormalProof4FHE.BlockBinary

/-! ## Arbitrary rewiring of the stored batch without gates -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "q" => modulus k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "Ix" => Index (dimension k) (count k) (width k)
local notation "Group" => Equiv.Perm (Index (dimension k) (count k) (width k))

noncomputable def encoding : Obs ≃ ((Ix) → Bool) :=
  Equiv.ofBijective (fun X i ↦ bit i X) <| by
    constructor
    · intro X Y h
      refine batch_ext (show q = 2^W by unfold modulus; rfl) ?_
      rintro _ ⟨i,rfl⟩
      exact congrFun h i
    intro f
    refine ⟨(Matrix.of fun i j ↦ (EntrySwap.digits k).symm fun a ↦ f (some i,j,a),
      fun j ↦ (EntrySwap.digits k).symm fun a ↦ f (none,j,a)),?_⟩
    funext ⟨i,j,a⟩
    cases i with
    | none => exact congrFun ((EntrySwap.digits k).apply_symm_apply (fun b ↦ f (none,j,b))) a
    | some i => exact congrFun ((EntrySwap.digits k).apply_symm_apply (fun b ↦ f (some i,j,b))) a

noncomputable def wire (σ : Group) (X : Obs) : Obs :=
  (encoding k).symm (encoding k X ∘ σ)

theorem at_wire (σ : Group) (X : Obs) (i : Ix) :
    bit i (wire k σ X) = bit (σ i) X :=
  congrFun ((encoding k).apply_symm_apply _) i

theorem wire_one (X : Obs) : wire k 1 X = X :=
  (encoding k).symm_apply_apply _

theorem wire_mul (σ τ : Group) (X : Obs) :
    wire k τ (wire k σ X) = wire k (σ * τ) X :=
  (encoding k).injective (funext fun i ↦
    (at_wire k τ _ _).trans ((at_wire k σ _ _).trans (at_wire k (σ * τ) X i).symm))

theorem wire_inverse (σ : Group) : Function.LeftInverse (wire k σ⁻¹) (wire k σ) := by
  intro X
  rw [wire_mul,mul_inv_cancel,wire_one]

theorem ideal_wire (σ : Group) (D : offer) :
    score idealView (applyMap k (wire k σ) D) = score idealView D := by
  have hb : Function.Bijective (wire k σ) :=
    ⟨(wire_inverse k σ).injective,Function.RightInverse.surjective
      (show Function.LeftInverse (wire k σ) (wire k σ⁻¹) by
        intro X; rw [wire_mul,inv_mul_cancel,wire_one])⟩
  rw [NativePublic.ideal_eq,NativePublic.ideal_eq]
  simp only [score,PartialSearch.event,liftObserver,apply_save,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.ofBijective _ hb) _ _ fun _ ↦ rfl

theorem cost (σ : Group) (D : offer) {r : ℕ} (hd : Mixture S D r) :
    Mixture S (applyMap k (wire k σ) D) r := by
  let G := fun Y : O ↦ save (wire k σ (readRaw Y))
  have hg : Builds S (pull G S) 0 := by
    refine .wires ?_
    rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨σ i,rfl⟩,?_⟩
    funext X
    simp only [Function.comp_apply,G,readView_storeTranscript]
    exact (at_wire k σ (readRaw X) i).symm
  obtain ⟨I,inst,μ,f,hp,h1,hf,ha⟩ := hd
  refine ⟨I,inst,μ,fun i ↦ f i ∘ G,hp,h1,?_,fun Y ↦ ha (G Y)⟩
  intro i
  have hr := (hf i).subst G
  rw [show pull G {f i} = {f i ∘ G} from Set.image_singleton] at hr
  simpa only [zero_add] using Builds.series hg hr

end

/-! ## Within-column pairing is a permutation of input positions -/

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "W" => width k
local notation "Col" => Fin (count k)

local notation "Ix" => Index (dimension k) (count k) (width k)
local notation "Group" => Equiv.Perm (Index (dimension k) (count k) (width k))

variable {l : ℕ}
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)

theorem shared (j : Col) (P : Pool) (A B : Obs) (h : WordSwap.Shares j P A B) :
    ∃ σ : Group, wire k σ B = A := by
  have he (i : Fin l) : ∃ b : Bool, ∀ y, A.1 (P (i,y)) j = B.1 (P (i,y ^^ b)) j := by
    rcases h.2.2 i with hi | hi
    · exact ⟨false,fun y ↦ by simpa using hi y⟩
    exact ⟨true,fun y ↦ by simpa using hi y⟩
  choose b hb using he
  let Y : Fin l × Bool × Fin W ↪ (Ix) :=
    ⟨fun a ↦ (some (P (a.1,a.2.1)),j,a.2.2), by
      rintro ⟨i,y,v⟩ ⟨i',y',v'⟩
      simp
      exact fun h₁ h₂ h₃ ↦ ⟨h₁,h₂,h₃⟩⟩
  let f := fun a : Fin l × Bool × Fin W ↦ (a.1,a.2.1 ^^ b a.1,a.2.2)
  have hf : Function.Involutive f := by rintro ⟨i,y,v⟩; simp [f]
  let π := hf.toPerm f
  let e := Equiv.ofInjective Y Y.injective
  let σ := π.extendDomain e
  refine ⟨σ,(encoding k).injective (funext fun x ↦ (at_wire k σ B x).trans ?_)⟩
  change bit (σ x) B = bit x A
  by_cases hx : x ∈ Set.range Y
  · obtain ⟨⟨i,y,v⟩,rfl⟩ := hx
    have ht : σ (Y (i,y,v)) = Y (i,y ^^ b i,v) :=
      Equiv.Perm.extendDomain_apply_image π e (i,y,v)
    rw [ht]
    change (word W (B.1 (P (i,y ^^ b i)) j)).getLsbD v =
      (word W (A.1 (P (i,y)) j)).getLsbD v
    rw [hb]
  rw [show σ x = x from Equiv.Perm.extendDomain_apply_not_subtype π e hx]
  rcases x with ⟨_|i,c,v⟩
  · simp only [bit,← h.1]
  have hi : A.1 i c = B.1 i c := by
    refine h.2.1 i c ?_
    rintro rfl ⟨a,y⟩ rfl
    exact hx ⟨(a,y,v),rfl⟩
  simp only [bit,hi]

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenSwap
