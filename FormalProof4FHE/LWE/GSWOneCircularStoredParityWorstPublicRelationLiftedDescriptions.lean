import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedSlice

/-! # Hardness on secret slices with polynomially many affine descriptions -/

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

abbrev Coefficients (d : ℕ) := Matrix (Fin d) (Fin N) R

def term (B : Ext) (F : Coefficients k (r k)) (c : V) (t : Secret k) : L :=
  let z := shift k (coeff k t) (offset k t)
  let A := masks e (0,B) + z.1
  (-(F * A), c ᵥ* A + z.2)

theorem term_phase (B : Ext) (a : U) (b : Y) (F : Coefficients k (r k)) (c : V)
    (t : Secret k) (h : binaryEmbed (merge (a,b)) = binaryEmbed a ᵥ* F + c) :
    phaseAt (term k e B F c t) a = effect k e B a b t := by
  let z := shift k (coeff k t) (offset k t)
  have hm : gadgetBlock k *ᵥ message k t (merge (a,b)) =
      binaryEmbed (merge (a,b)) ᵥ* z.1 + z.2 := by
    rw [fixed_message,affine_phase]
    rfl
  have hb : binaryEmbed b ᵥ* B = binaryEmbed (merge (a,b)) ᵥ* masks e (0,B) := by
    rw [joined,vecMul_zero,zero_add]
  rw [effect,hm,hb,h]
  change c ᵥ* (masks e (0,B) + z.1) + z.2 -
    binaryEmbed a ᵥ* (-(F * (masks e (0,B) + z.1))) = _
  rw [vecMul_neg,← vecMul_vecMul,vecMul_add,vecMul_add,add_vecMul,add_vecMul]
  abel

/-- The pivots contain the independent bits a. Each choice fixes both an
affine lift of a to the full secret and the entire encrypted message. -/
def Described (q : ℕ) (b : U → Y) (t : U → Secret k) : Prop :=
  ∃ (F : Fin q → Coefficients k (r k)) (c : Fin q → V) (m : Fin q → Secret k)
    (pick : U → Fin q), ∀ a, binaryEmbed (merge (a,b a)) =
      binaryEmbed a ᵥ* F (pick a) + c (pick a) ∧ t a = m (pick a)

def PrefixBound (f : Guess k) (q : ℕ) (δ : ℝ) :=
  ∀ (Z : Batch k) (u : Fin q → L) (pick : U → Fin q),
    (𝔼 a, prefixResponse k f e Z (u (pick a)) a) ≤ δ

theorem slice_bound (f : Guess k) {q : ℕ} {δ : ℝ} (h : PrefixBound k e f q δ)
    (b : U → Y) (t : U → Secret k) (hd : Described k e q b t) :
    (𝔼 a, checked k f (merge (a,b a)) (t a)) ≤ δ := by
  obtain ⟨F,c,m,pick,hp⟩ := hd
  simp_rw [slice_law]
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro B _
  have ht (a : U) : prefixResponse k f e (outer k e B)
      (0,effect k e B a (b a) (t a)) a =
      prefixResponse k f e (outer k e B) (term k e B (F (pick a)) (c (pick a)) (m (pick a))) a := by
    conv_rhs => rw [prefix_normal,term_phase k e B a (b a) _ _ _ (hp a).1]
    rw [(hp a).2]
  simp_rw [ht]
  exact h _ (fun i ↦ term k e B (F i) (c i) (m i)) pick

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
