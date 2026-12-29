import FormalProof4FHE.LWE.GSWOneCircularPairMarkersSecurity

/-! # Single-position adjustments for disjoint groups -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupOffsets
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open SparseSigns (Room twice)
open Transversal (pick)
open NativeParity (offset)
open SparseClique (few)

/-! ## Disjoint groups supporting the short projected secret -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "halfN" => SparseSigns.half k
local notation "a0" => (2*(k+1)^4)
local notation "Select" => Fin (FreeSet.amount k) → Fin ((2*(k+1)^4))
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)
local notation "Pool" => Finset (Finset (Fin (dimension k)))

def choices (e : Layout) : Pool := Finset.univ.image (pick e)

theorem mem (e : Layout) (x : Select) : pick e x ∈ choices k e :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

noncomputable def enumerate (e : Layout) : (Select) ≃ ↥(choices k e) :=
  Equiv.ofBijective (fun x ↦ ⟨pick e x,mem k e x⟩) (by
    constructor
    · exact fun _ _ h ↦ Transversal.pick_injective e (congrArg Subtype.val h)
    intro A
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp A.property
    exact ⟨x,Subtype.ext hx⟩)

theorem number (e : Layout) : (choices k e).card = a0^m := by
  rw [choices,Finset.card_image_of_injective _ (Transversal.pick_injective e),
    Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem plenty (e : Layout) (hk : FreeSet.Ready k) {b : ℕ} (hb : b ≤ K^halfN) :
    Room k (choices k e) halfN b := by
  constructor
  · intro A hA
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
    exact (Transversal.pick_size e x).trans (twice k).symm
  rw [SparseSigns.twice,number,mul_assoc,mul_assoc]
  have hn : N = 2*K^5 := Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq k
  have hh : halfN ≤ N := by
    have he : m ≤ K := hk.2.2.trans (Nat.log_le_self _ _)
    have := twice k
    have : K ≤ K^5 := Nat.le_self_pow (by decide) _
    omega
  have hu : (few N halfN).card ≤ N^halfN * 2^halfN :=
    (SparseClique.few_le _ hh).trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
  refine (Nat.mul_le_mul hu (Nat.mul_le_mul hb (FreeSet.capacity k hk.2.1))).trans ?_
  rw [hn,← SparseSigns.twice,pow_mul K 2,pow_mul (2*K^4) 2,
    ← mul_pow,← mul_pow,← mul_pow]
  exact le_of_eq (by ring)

theorem layout (hk : FreeSet.Ready k) : Nonempty (Layout) := by
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  refine (Nat.mul_le_mul_right _ (hk.2.2.trans (Nat.log_le_self _ _))).trans ?_
  exact le_of_eq (by ring)

end

/-! ## Simultaneous arbitrary offsets selected in disjoint groups -/

section
variable (k : ℕ)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Col" => Fin (count k)
local notation "Select" => Fin (FreeSet.amount k) → Fin ((2*(k+1)^4))
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)
local notation "Member" => Fin (FreeSet.amount k) → Fin (2*(k+1)^4) → Affine.Body k

noncomputable def signRows (t : Ks) (v : I → Y) : Mask :=
  Matrix.of fun i c ↦ if t i then v i c else -v i c

noncomputable def unary (t : Ks) (v : I → Y) : Obs :=
  (signRows k t v,binaryEmbed t ᵥ* signRows k t v)

theorem contribution (t : Ks) (v : I → Y) (A : Rows) (i : I) (c : Col) :
    (binaryEmbed t i - binaryEmbed (FreshSphere.flip t A) i) * signRows k t v i c =
      if i ∈ A then v i c else 0 := by
  by_cases hi : i ∈ A <;> cases ht : t i <;> simp [binaryEmbed,FreshSphere.flip,hi,ht,signRows]

theorem selected (t : Ks) (v : I → Y) (A : Rows) :
    offset (FreshSphere.flip t A) (unary k t v) = ∑ i ∈ A, v i := by
  unfold unary offset
  rw [← Matrix.sub_vecMul]
  funext c
  simp only [Matrix.vecMul,dotProduct,Pi.sub_apply,contribution,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_apply]

noncomputable def includeAll (e : Layout) (u : Member) : I → Y :=
  Function.extend e (Function.uncurry u) 0

theorem inside (t : Ks) (e : Layout) (u : Member) (x : Select) :
    offset (FreshSphere.flip t (pick e x)) (unary k t (includeAll k e u)) = ∑ i, u i (x i) := by
  rw [selected,pick,Finset.sum_image]
  · simp only [includeAll,e.injective.extend_apply,Function.uncurry_apply_pair]
  exact (show Function.Injective (fun i ↦ e (i,x i)) from fun _ _ he ↦
    congrArg Prod.fst (e.injective he)).injOn

theorem add (s : Ks) (a b : Obs) : offset s (a+b) = offset s a + offset s b := by
  simp only [offset,Prod.snd_add,Prod.fst_add,Matrix.vecMul_add]
  abel

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupOffsets
