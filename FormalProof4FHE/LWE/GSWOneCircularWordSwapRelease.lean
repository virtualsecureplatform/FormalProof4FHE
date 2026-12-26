import FormalProof4FHE.LWE.GSWOneCircularWordSwapSecurity

/-! # Releasing every mask value and recovering the exact original with the order bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordSwap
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

open NativeWord (column vector bottom bottom_rep Accurate)
open NativeParity (accept)
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeBias (correlated independentMean)
open NativePublic (run bump front)
open HelperEntropy (exchange)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (run)

local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeParity (Slice Control selectRow conditional advantage_le control_of_offset)
open HelperEntropy (displacement)

local notation "Col" => Fin (count k)
local notation "Pool" l:arg => Fin l × Bool ↪ Fin (dimension k)

variable {l : ℕ}
local notation "MapP" => Fin (count k) → (Fin l × Bool ↪ Fin (dimension k))

def values (a b : ℕ) := (min a b,max a b)

theorem flip (a b : ℕ) : values a b = values b a := by simp [values,min_comm a b,max_comm a b]

theorem ordered_values {x y a b : ℕ} (h : values x y = values a b)
    (hc : decide (x < y) = decide (a < b)) : x = a ∧ y = b := by
  simp only [values,Prod.mk.injEq] at h
  simp only [decide_eq_decide] at hc
  omega

/-- The tag bit is needed only to undo sorting. Ties use false. -/
noncomputable def release (P : MapP) (A : Obs) :=
  (A.2,
    fun (j : Col) (i : Fin N) ↦
      if Control k j ∧ (∃ z, P j z = i) then (0 : ZMod (modulus k)) else A.1 i j,
    fun (j : Col) (i : Fin l) ↦
      values (A.1 (P j (i,false)) j).val (A.1 (P j (i,true)) j).val)

def tags (P : MapP) (A : Obs) := fun j ↦ order j (P j) A

theorem complete (P : MapP) (A B : Obs) (hh : release k P A = release k P B)
    (ht : tags k P A = tags k P B) : A = B := by
  obtain ⟨hb,hm,hp⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
  refine Prod.ext ?_ hb
  ext i j
  by_cases hc : Control k j ∧ (∃ z, P j z = i)
  · obtain ⟨_,⟨⟨u,b⟩,rfl⟩⟩ := hc
    have hv := ordered_values (congrFun (congrFun hp j) u) (congrFun (congrFun ht j) u)
    cases b
    · exact ZMod.val_injective _ hv.1
    exact ZMod.val_injective _ hv.2
  simpa only [ite_eq_right hc] using congrFun (congrFun hm j) i

theorem release_eq (P : MapP) (A B : Obs) (j : Col) (hj : Control k j)
    (h : Shares j (P j) A B) : release k P A = release k P B := by
  refine Prod.ext h.1 (Prod.ext ?_ ?_)
  · funext c i
    simp only [release]
    split
    · rfl
    rename_i hn
    apply h.2.1
    intro he p hp
    subst c
    exact hn ⟨hj,p,hp.symm⟩
  funext c i
  simp only [release]
  by_cases he : c = j
  · subst c
    rcases h.2.2 i with he|he
    · rw [he false,he true]
    rw [he false,he true]
    exact flip _ _
  have hw (x) := h.2.1 (P c (i,x)) c (fun ht ↦ (he ht).elim)
  rw [hw false,hw true]

theorem sorted_pairs : pairs k 0 0 = 39*k + 36 := by
  unfold pairs
  ring

theorem pairs_le (r b : ℕ) (hb : b ≤ k+1) :
    pairs k r b ≤ (15*4^(r+1)+3)*(k+1) := by
  have ht : 2*(k+1)+2*b+k+1 ≤ 5*(k+1) := by omega
  calc
    _ ≤ 3 * (4^(r+1)*(5*(k+1)) + (k+1)) := by
      unfold pairs
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.le_succ _))
    _ = _ := by ring

theorem layout (r b : ℕ) (hb : b ≤ k+1) (hc : 15*4^(r+1)+3 ≤ (k+1)^4) :
    Nonempty (Fin (pairs k r b) × Bool ↪ Fin N) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_fin,dim_formula]
  rw [mul_comm]
  refine Nat.mul_le_mul_left _ ((pairs_le k r b hb).trans ?_)
  exact (Nat.mul_le_mul_right _ hc).trans_eq (pow_succ _ 4).symm

theorem available (r : ℕ) :
    ∀ᶠ i in atTop, ∀ b ≤ i+1,
      Nonempty (Fin (pairs i r b) × Bool ↪ Fin (dimension i)) := by
  filter_upwards [eventually_ge_atTop (15*4^(r+1)+3)] with i hi b hb
  exact layout i r b hb (hi.trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)))

def Factors (D : offer) :=
  ∃ (l : ℕ) (P : Col → (Pool l)), pairs k 0 0 ≤ l ∧
    ∀ A B, release k P A = release k P B →
      accept (rawTest D) A = accept (rawTest D) B

theorem unordered_of_release (D : offer) (h : Factors k D) : Unordered k D := by
  obtain ⟨l,P,hl,hP⟩ := h
  exact ⟨l,P,hl,fun j hj A B he ↦ hP A B (release_eq k P A B j hj he)⟩

/-- Unrestricted processing of every response, the public key and all
the mask values with only the indicated pairs sorted. -/
theorem projected (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, Factors i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  unordered D (hd.mono (fun i hi ↦ unordered_of_release i _ hi))

end

end FormalProof4FHE.LWE.GSWOneCircular.WordSwap
