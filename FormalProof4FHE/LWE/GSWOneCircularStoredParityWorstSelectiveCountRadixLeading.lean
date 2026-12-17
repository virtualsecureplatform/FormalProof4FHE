import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixTwoFinder

/-! # Retaining only the high bits of each syndrome coordinate -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)

variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

variable {l : ℕ} (tag : Secret k → Fin l → Bool) (m : ℕ)
variable (A : Table k) (b : Record k → Body k)

open Correction.Affine.Rigidity.Public.Rows (witness index)
open Correction.Affine.Rigidity.Public.Rows.Projection
open TFHE.NoiseBounds
variable (H : Matrix (Fin (size k)) (Fin (count k)) (ZMod (modulus k))) (E : Table k)
local notation "Y₀" => (embedRows k C * H + E)

variable (J : HSeed k) (y : Body k)


variable (W : Columns k)

open IntervalCover.Circuit.Gates.Elimination
open Correction.Affine.Rigidity.Public.Rows (Coords)
open LeftoverHash
variable (T : Columns k → Secret k) (P : Polynomial ℕ)
variable (U : Columns k → Secret k)


def leading (x : R) := x.val / wideRadius k

theorem leading_bound (hk : 1 ≤ k) (x : R) : leading k x < 2 ^ scale k := by
  apply (Nat.div_lt_iff_lt_mul (by unfold wideRadius GSWOneCircular.weight radius; positivity :
    0 < wideRadius k)).mpr
  rw [radius_eq k hk]
  exact x.val_lt

theorem leading_close (x y : R) (h : leading k x = leading k y) :
    Dual.mag (x-y) ≤ wideRadius k := by
  have hr : 0 < wideRadius k := by unfold wideRadius GSWOneCircular.weight radius; positivity
  have hx := Nat.mod_add_div x.val (wideRadius k)
  have hy := Nat.mod_add_div y.val (wideRadius k)
  unfold leading at h
  rw [h] at hx
  have he : x-y = ((↑x.val - ↑y.val : ℤ) : R) := by simp
  rw [he]
  refine (centeredRepr_intCast_natAbs_le _).trans ?_
  have := Nat.mod_lt x.val hr
  have := Nat.mod_lt y.val hr
  omega

noncomputable def highTag (t : Secret k) :=
  fun i ↦ leading k ((asMatrix k W *ᵥ candidate k (save (A,0)) t) i)

theorem high_near (t : Secret k) (hn : t ≠ s) (hs : Short k (pairVector k s A t))
    (ht : highTag k A W t = highTag k A W s) : nearHit k s A W t := by
  refine ⟨hn,hs,fun i ↦ ?_⟩
  rw [pairVector,mulVec_sub,Pi.sub_apply]
  exact (leading_close k _ _ (congrFun ht i)).trans (Nat.le_add_right _ _)

noncomputable def highCode :
    (Fin (depth k) → Fin (2 ^ scale k)) ≃ (Fin (scale k ^ 3) → Bool) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_bool,depth,← pow_mul]
    congr 1
    ring)

noncomputable def highBits (t : Secret k) :=
  highCode k (fun i ↦ ⟨highTag k A W t i % (2 ^ scale k),Nat.mod_lt _ (by positivity)⟩)

theorem highBits_eq (hk : 1 ≤ k) (t : Secret k)
    (h : highBits k A W t = highBits k A W s) : highTag k A W t = highTag k A W s := by
  funext i
  have he := congrArg Fin.val (congrFun ((highCode k).injective h) i)
  simpa only [highTag,Nat.mod_eq_of_lt (leading_bound k hk _)] using he

theorem high_peer (hk : 11 ≤ k) (he : E ∈ support Z)
    (h : shared k f s C Q (highBits k Y₀ W) m Y₀ b)
    (t : Secret k) (ht : t ∈ peers k f s C Q (highBits k Y₀ W) Y₀ b)
    (hne : t ≠ s) : nearHit k s Y₀ W t := by
  obtain ⟨htag,hc,_⟩ := peer_facts k f s C Q _ m Y₀ b h t ht
  exact high_near k s Y₀ W t hne (pair_short k s C H E hk he t hc)
    (highBits_eq k s Y₀ W (by omega) t htag)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
