import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedParity

/-! # Decision security for arbitrary stored-key observers on the same secret slices -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Rad" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "sig" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Worst.Fragile (prefixTest prefixResponse prefix_menu)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)
local notation "g" => native k
variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (N - r k) M
local notation "L" => HalfAt r k
local notation "U" => Bits (r k)
local notation "Y" => Bits (N - r k)
local notation "merge" => Restriction.join e Bool
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g pub

def ShiftBound (D : ViewObserver k) (q : ℕ) (δ : ℝ) :=
  ∀ (B : Ext) (u : Fin q → L) (pick : U → Fin q),
    (𝔼 a, |diff k D e (outer k e B) (u (pick a)) a|) ≤ δ

theorem against_base (D : ViewObserver k) {q : ℕ} {δ : ℝ} (h : ShiftBound k e D q δ)
    (b : U → Y) (t : U → Secret k) (hd : Described k e q b t) :
    (𝔼 a, |observe k D (merge (a,b a)) (t a) - 𝔼 B, base k e D B a|) ≤ δ := by
  obtain ⟨F,c,m,pick,hp⟩ := hd
  simp_rw [observe_law,Finset.expect_add_distrib,add_sub_cancel_right]
  refine le_trans (Finset.expect_le_expect fun a _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro B _
  have ht (a : U) : diff k D e (outer k e B) (0,effect k e B a (b a) (t a)) a =
      diff k D e (outer k e B) (term k e B (F (pick a)) (c (pick a)) (m (pick a))) a := by
    unfold diff
    conv_rhs => rw [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.normalize,
      term_phase k e B a (b a) _ _ _ (hp a).1]
    rw [(hp a).2]
  simp_rw [ht]
  exact h B (fun i ↦ term k e B (F i) (c i) (m i)) pick

def blank : Secret k := fun _ ↦ false

noncomputable def difference (D : ViewObserver k) (s t : Secret k) :=
  |observe k D s t - observe k D s (blank k)|

theorem decision_slice (D : ViewObserver k) {q : ℕ} {δ : ℝ} (h : ShiftBound k e D q δ)
    (b : U → Y) (t : U → Secret k) (hd : Described k e q b t) :
    (𝔼 a, difference k D (merge (a,b a)) (t a)) ≤ δ + δ := by
  have hz : Described k e q b (fun _ ↦ blank k) := by
    obtain ⟨F,c,m,pick,hp⟩ := hd
    exact ⟨F,c,fun _ ↦ blank k,pick,fun a ↦ ⟨(hp a).1,rfl⟩⟩
  refine le_trans ?_ (add_le_add (against_base k e D h b t hd) (against_base k e D h b _ hz))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro a _
  unfold difference
  rw [abs_sub_comm (observe k D _ (blank k)) (𝔼 B, base k e D B a)]
  exact abs_sub_le _ _ _

noncomputable def discrepancy (D : ViewObserver k) (m : Secret k → Secret k) :=
  𝔼 s, difference k D s (m s)

theorem decision_partition (D : ViewObserver k) (m : Secret k → Secret k) {q : ℕ} {δ : ℝ}
    (h : ShiftBound k e D q δ) (hm : Partitioned k e q m) : discrepancy k D m ≤ δ + δ := by
  obtain ⟨π,hπ⟩ := hm
  let v := fun s ↦ difference k D s (m s)
  rw [discrepancy,← Fintype.expect_equiv (merge) (fun x ↦ v (merge x)) v (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product]
  have he (a : U) : (𝔼 y : Y, v (merge (a,y))) = 𝔼 y : Y, v (merge (a,π a y)) :=
    (Fintype.expect_equiv (π a) _ _ fun _ ↦ rfl).symm
  simp_rw [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun y _ ↦ decision_slice k e D h _ _ (hπ y)

theorem decision_uniform (hl : Hard r) (B P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j (D : ViewObserver j), Within B j D → ∀ (E : LayoutAt r j)
        (m : Secret j → Secret j), Partitioned j E (P.eval j) m → discrepancy j D m ≤ ε j := by
  obtain ⟨δ,hd,hu⟩ := uniform_menu B P hl
  refine ⟨fun j ↦ δ j + δ j,negligible_ofReal_add hd hd,?_⟩
  intro j D hD E m hm
  exact decision_partition j E D m (fun A ↦ hu j D hD E (fun _ ↦ outer j E A)) hm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
