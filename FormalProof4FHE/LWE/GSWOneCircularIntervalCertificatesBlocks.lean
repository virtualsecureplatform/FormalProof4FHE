import FormalProof4FHE.LWE.GSWOneCircularFreshCertificatesSecurity

/-! # Independent interval translations on uniformly sampled subsets -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCertificates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open BlockChance (Room)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open PairCertificates (Admits event tail)
open RareShift (step)

open BlockMean (Coins lift)
open BlockChance (block)
open LocalLevels (Agrees Valid)
open IntervalCover (noise)

/-! ## Independent randomness in every interval block -/

section

variable {I : Type} [Fintype I] [DecidableEq I] {K : I → Type} [∀ i, Fintype (K i)] [∀ i, AddCommGroup (K i)]

theorem projection (i : I) (f : K i → ℝ) : (𝔼 u : ∀ i, K i, f (u i)) = 𝔼 v, f v := by
  have he (v : K i) : (𝔼 u : ∀ i, K i, f (u i)) =
      𝔼 u : ∀ i, K i, f (u i + v) := by
    let e : ∀ i, K i := Function.update 0 i v
    symm
    refine Fintype.expect_equiv (Equiv.addRight e) _ _ fun u ↦ ?_
    simp [e]
  have h (u : ∀ i, K i) : (𝔼 v, f (u i + v)) = 𝔼 v, f v :=
    Fintype.expect_equiv (Equiv.addLeft (u i)) _ _ fun _ ↦ rfl
  calc
    _ = 𝔼 v : K i, 𝔼 u : ∀ i, K i, f (u i + v) := by
      simp_rw [← he]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by rw [Finset.expect_comm]; simp_rw [h]; simp

end

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "Perm" => Equiv.Perm (Fin (dimension k))

variable (H : Finset (Fin (dimension k)))

abbrev Tape := (π : Perm) → Coins k (block H π)

noncomputable def move (a : ℕ) (j : Perm × Tape k H) : Y :=
  lift k (block H j.1) a (j.2 j.1)

theorem mean {a j : ℕ} {ε : ℝ} {F : Y → ℝ} (h : BlockMean.SmallMeans k a F ε j)
    (hc : H.card = dimension j) (v : Y) :
    |step (move k H a) F v| ≤ ε := by
  unfold step move
  rw [← Finset.univ_product_univ,Finset.expect_product]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro π _
  have e := projection (K := fun σ ↦ Coins k (block H σ)) π
    (fun b ↦ F (v + lift k (block H π) a b))
  exact (congrArg abs e).trans_le
    (PairPacking.common k h _ ((BlockChance.card H π).trans hc) v)

end

/-! ## Agreement on all free responses in the interval family -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))
local notation "χ" => noise k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)

local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d

local notation "Every" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Edge" => Fin (dimension k) × Fin (dimension k)

def same (a : ℕ) (v y : Y) := Agrees k Every a y v

def detail (v : Y) (p : Edge) (d : Level) :=
  (v (atPair p.1 p.2 d),v (atPair p.2 p.1 d))

theorem agree_iff {a : ℕ} {w v : Y} (h : Agrees k Every a w v) (x : Y) :
    same k a x w ↔ same k a x v := by
  apply and_congr
  · exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [h.1 j hj]
  refine forall_congr' fun i ↦ forall_congr' fun u ↦ forall_congr' fun d ↦ forall_congr' fun hd ↦ ?_
  obtain ⟨hl,hr,he⟩ := h.2 i u d hd
  rw [hl,hr]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun hu ↦ by rw [he d₀ h₀ hu]

theorem admits (a : ℕ) (H : SetK) :
    Admits (same k a) (detail k) (event H (Tape k H)) (move k H a) := by
  refine ⟨fun x ↦ ⟨fun _ _ ↦ rfl,fun _ _ _ _ ↦ ⟨rfl,rfl,fun _ _ _ ↦ rfl⟩⟩,?_,?_⟩
  · intro x y j
    exact agree_iff k (PairPaths.free k a (j.2 j.1) y) x
  intro y j p hp
  have hn : ¬Meets (block H j.1) p := fun h ↦ hp ⟨p,Finset.mem_singleton_self _,h⟩
  have hs := PairPaths.same k a (j.2 j.1) y (V := {p}) (by simpa using hn)
  funext d
  exact Prod.ext (hs p (Finset.mem_singleton_self _) d).1 (hs p (Finset.mem_singleton_self _) d).2

def Determines (a r : ℕ) (D : O) := StoredDifferences.Determines k (same k a) (detail k) r D

def Certified (a r : ℕ) (D : O) := StoredDifferences.Certified k (same k a) (detail k) r D

def Mixed (a r : ℕ) (δ : ℝ) (D : O) := StoredDifferences.Mixed k (same k a) (detail k) r δ D

theorem estimate {j a r : ℕ} {δ ε : ℝ} {D : O} (hd : Mixed k a r δ D)
    (hm : dimension j ≤ N) (hr : Room N (dimension j) r (band k))
    (he : BlockMean.SmallMeans k a (BlockMean.profile k D) ε j) :
    adv D ≤ (2^rounds k-1)*ε + (2^rounds k*δ + tail k) := by
  obtain ⟨H,hH⟩ := StoredDifferences.block_of_size k hm
  rw [← hH] at hr
  exact StoredDifferences.finite k χ _ _ H _ (admits k a H) hr hd (mean k H he hH)

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCertificates
