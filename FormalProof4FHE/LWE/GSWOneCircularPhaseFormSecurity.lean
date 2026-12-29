import FormalProof4FHE.LWE.GSWOneCircularPhaseFormAlgebra

/-! # A binary LWE comparison for lists of affine descriptions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseForm
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows)
open PrecisionGates (twoWidths)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open AnchoredHint (attachOne raw headRow)
open CoveredHint (Few)
open NativeBlock (Apart Consistent)
open Mini.Remix (index_negligible)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## A circuit for every fixed affine correction on the vectors -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
section

variable (i : ℕ) {d : ℕ}
local notation "Test" => BatchTranscript (ZMod (modulus i)) d (Nat.choose d 2) → ProbComp Bool
local notation "Tri" => BatchTranscript (ZMod (modulus i)) d (Nat.choose d 2)
local notation "N" => Nat.choose d 2
local notation "w" => width i
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus i) d) (Nat.choose d 2)
local notation "Wire" => batch (modulus i) d (Nat.choose d 2) (width i)
local notation "All" => BatchTranscript (ZMod (modulus i)) d (count i)
local notation "base" => batch (modulus i) d (count i) (width i)
local notation "plain" s:arg => Tangent.Twin.fixed (narrow i) (count i) s
local notation "coins" => Fin (Nat.choose d 2) → Associated.Tape i
local notation "tape" => Associated.fill i (Nat.choose d 2)
local notation "Vec" => Fin (d.choose 2) → Fin (d+1) → ZMod (modulus i)
local notation "Keys" => Bits d

def observeAt (Z : Vec) (G : Mask) (F : Test) (X : Tri) :=
  F (translate Z (X.1 + rows G,X.2))

def project (h : N ≤ count i) (Z : Vec) (G : Mask) (F : Test) (Y : All) :=
  observeAt i Z G F (firstCols h Y)

noncomputable def difference (s : Keys) (Z : Vec) (G : Mask) (F : Test) :=
  |(𝔼 t : coins, 𝔼 T, Pr[= true | F (draw s Z (tape t) G T)].toReal) - score ($ᵗ Tri) F|

theorem compiled (h : N ≤ count i) (Z : Vec) (G : Mask) (F : Test) {r : ℕ}
    (hf : Mixture Wire F r) :
    Mixture base (project i h Z G F) ((d+1)*N*w*adder w + r) := by
  have hp : modulus i = 2^w := by unfold modulus; rfl
  let H := fun X : All ↦ ((firstCols h X).1 + (rows G + rows (tail Z)),
    (firstCols h X).2 + (-head Z))
  have ht : BatchSize base w H (adder w) := by
    have hx := AnchoredHint.select (p := modulus i) (d := d) («w» := w) (Fin.castLE h)
    constructor
    · exact fun j c ↦ (plus hp (hx.mask j c) (constant (G c j + tail Z c j))).budget
        (by omega)
    exact fun c ↦ (plus hp (hx.body c) (constant (-head Z c))).budget (by omega)
  have he : project i h Z G F = fun X ↦ F (H X) := by
    funext X
    simp only [project,observeAt,translate,H,add_assoc,sub_eq_add_neg]
  rw [he]
  exact NativeCoupled.compose _ (bundle ht) hf

theorem fair (h : N ≤ count i) (Z : Vec) (G : Mask) (F : Test) :
    score ($ᵗ All) (project i h Z G F) = score ($ᵗ Tri) F := by
  simp only [score,project,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [AnchoredHint.prefix_average h (fun X ↦ Pr[= true | observeAt i Z G F X].toReal)]
  refine Fintype.expect_equiv (Equiv.addRight ((rows G + rows (tail Z),-head Z) : Tri)) _ _
    fun ⟨A,y⟩ ↦ ?_
  simp [observeAt,translate,Prod.mk_add_mk,sub_eq_add_neg,add_assoc]

theorem equal (h : N ≤ count i) (s : Keys) (Z W : Vec) (hz : phase s Z = phase s W)
    (G : Mask) (F : Test) :
    difference i s Z G F =
      |score (plain s) (project i h W G F) - score ($ᵗ All) (project i h W G F)| := by
  rw [fair,difference]
  refine congrArg abs (congrArg (fun a ↦ a - score ($ᵗ Tri) F) ?_)
  unfold score project
  rw [probOutput_congr rfl (prefix_law (narrow i) s h _),PartialSearch.event,
    AnchoredHint.fixed_mean]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  exact (same s Z W hz (tape t) G (fun X ↦ Pr[= true | F X].toReal)).trans
    (law s W (tape t) G (fun X ↦ Pr[= true | F X].toReal))

end

end

/-! ## A common binary LWE bound for all the vector laws -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "d" => dimension (atRoot k)
local notation "Test" => BatchTranscript (ZMod (modulus idx)) d (Nat.choose d 2) → ProbComp Bool
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus idx) d) (Nat.choose d 2)
local notation "Wire" => batch (modulus idx) d (Nat.choose d 2) (width idx)
local notation "base" => batch (modulus idx) d (count idx) (width idx)
local notation "bill" P:arg => Polynomial.eval (atRoot k) (CoveredHint.budget (NativeTable.rescale P))
local notation "Ks" => Bits (dimension (atRoot k))
local notation "cells" => Bits (dimension (atRoot k)) → Finset (Fin (dimension (atRoot k)))
local notation "Vec" => Fin (Nat.choose (dimension (atRoot k)) 2) →
  Fin (dimension (atRoot k)+1) → ZMod (modulus (atRoot k))
local notation "Matrices" => Fin (Nat.choose (dimension (atRoot k)) 2) →
  Matrix (Fin (dimension (atRoot k)+1)) (Fin (dimension (atRoot k)+1)) (ZMod (modulus (atRoot k)))
local notation "active" => NativeBlock.Price (atRoot k) (narrow (atRoot k))
  (twoWidths (atRoot k))

theorem cost (P : Polynomial ℕ) (Z : Vec) (G : Mask) (F : Test)
    (hf : Mixture Wire F (P.eval k)) :
    Mixture base (project idx (VectorOnly.enough k le_rfl) Z G F) (bill P) := by
  obtain ⟨I,hI,p,f,hp,ht,hf',he⟩ := compiled idx (VectorOnly.enough k le_rfl) Z G F hf
  refine ⟨I,hI,p,f,hp,ht,fun x ↦ (hf' x).budget ?_,he⟩
  simp only [CoveredHint.budget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq,adder,width,scale]
  exact Nat.add_le_add (by gcongr; exact Nat.choose_le_pow _ _) (NativeTable.rescale_bound k P)

def Bound (r j : ℕ) (ε : ℝ) :=
  ∀ (U : cells), Consistent U → (∀ s, twoWidths idx ≤ (U s).card) →
    ∀ (Z W : Ks → Vec) (G : Ks → Mask) (F : Ks → (Test)),
      Few U (fun s ↦ (W s,G s,F s)) j →
      (∀ s, phase s (Z s) = phase s (W s)) →
      (∀ s, Mixture Wire (F s) r) →
      (𝔼 s, difference idx s (Z s) (G s) (F s)) ≤ ε

theorem finite (P J : Polynomial ℕ) {ε : ℝ}
    (hp : active (bill P) ((NativeTable.rescale J).eval idx) ε) :
    Bound k (P.eval k) (J.eval k) ε := by
  intro U hu ht Z W G F hw hz hf
  have hv : Few U (fun s ↦ (W s,G s,F s)) ((NativeTable.rescale J).eval idx) := by
    intro s
    obtain ⟨A,ha,hh⟩ := hw s
    exact ⟨A,ha.trans (NativeTable.rescale_bound k J),hh⟩
  let h := VectorOnly.enough k (show d ≤ d from le_rfl)
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_))
    (CoveredHint.price k hp U hu ht _ hv (fun t ↦ project idx h t.1 t.2.1 t.2.2)
      (fun s ↦ cost k P _ _ _ (hf s)))
  exact fun s _ ↦ equal idx h s (Z s) (W s) (hz s) _ _

theorem matrices {r j : ℕ} {ε : ℝ} (hb : Bound k r j ε)
    (U : cells) (hu : Consistent U) (ht : ∀ s, twoWidths idx ≤ (U s).card)
    (K : Ks → Matrices) (G : Ks → Mask) (F : Ks → (Test))
    (hj : Few U (fun s ↦ (K s,G s,F s)) j) (hk : ∀ s c, Cancels (U s) (K s c))
    (hf : ∀ s, Mixture Wire (F s) r) :
    (𝔼 s, difference idx s (form s (K s)) (G s) (F s)) ≤ ε := by
  exact hb U hu ht _ (fun s ↦ model (U s) s (K s)) G F
    (few U hu K (fun s ↦ (G s,F s)) hj) (fun s ↦ represents (hk s) s) hf

theorem security (hl : Hard twoWidths) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, Bound i (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := NativeBlock.pricing twoWidths hl
    (CoveredHint.budget (NativeTable.rescale P)) (NativeTable.rescale J)
  exact ⟨fun i ↦ ε (atRoot i),index_negligible he,fun i ↦ finite i P J (h _)⟩

end

end

/-! ## Security for families satisfying the matrix criterion -/

section

local notation "idx" i:arg => atRoot i
local notation "n" i:arg => dimension (atRoot i)
local notation "Ks" i:arg => Bits (dimension (atRoot i))
local notation "cells" i:arg =>
  Bits (dimension (atRoot i)) → Finset (Fin (dimension (atRoot i)))
local notation "Vec" i:arg => Fin (Nat.choose (dimension (atRoot i)) 2) →
  Fin (dimension (atRoot i)+1) → ZMod (modulus (atRoot i))
local notation "Matrices" i:arg => Fin (Nat.choose (dimension (atRoot i)) 2) →
  Matrix (Fin (dimension (atRoot i)+1)) (Fin (dimension (atRoot i)+1)) (ZMod (modulus (atRoot i)))
local notation "Errors" i:arg => Recycle.Table (Recycle.Vec (modulus (idx i)) (n i))
  (Nat.choose (n i) 2)
local notation "Test" i:arg => BatchTranscript (ZMod (modulus (idx i))) (n i) (Nat.choose (n i) 2)
  → ProbComp Bool
local notation "Wire" i:arg => batch (modulus (idx i)) (n i) (Nat.choose (n i) 2) (width (idx i))

/-- The auxiliary randomness is averaged last. The common bound permits
both the cell partition and all the lists to depend on it. -/
theorem protected_family (hl : Hard twoWidths) (P J : Polynomial ℕ)
    {R : ℕ → Type} [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)]
    (U : ∀ i, R i → (cells i)) (K : ∀ i, R i → (Ks i) → (Matrices i))
    (G : ∀ i, R i → (Ks i) → (Errors i)) (F : ∀ i, R i → (Ks i) → (Test i))
    (hu : ∀ᶠ i in atTop, ∀ r, Consistent (U i r))
    (ht : ∀ᶠ i in atTop, ∀ r s, twoWidths (idx i) ≤ (U i r s).card)
    (hj : ∀ᶠ i in atTop, ∀ r, Few (U i r) (fun s ↦ (K i r s,G i r s,F i r s)) (J.eval i))
    (hk : ∀ᶠ i in atTop, ∀ r s c, Cancels (U i r s) (K i r s c))
    (hf : ∀ᶠ i in atTop, ∀ r s, Mixture (Wire i) (F i r s) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (𝔼 r, 𝔼 s, difference (idx i) s (form s (K i r s)) (G i r s) (F i r s))) := by
  obtain ⟨ε,he,h⟩ := security hl P J
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hu,ht,hj,hk,hf] with i h₁ h₂ h₃ h₄ h₅
  apply ENNReal.ofReal_le_ofReal
  exact Finset.expect_le Finset.univ_nonempty fun r _ ↦
    matrices i (h i) _ (h₁ r) (h₂ r) (K i r) _ _ (h₃ r) (h₄ r) (h₅ r)

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseForm
