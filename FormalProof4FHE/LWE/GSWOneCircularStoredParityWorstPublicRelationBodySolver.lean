import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyHash

/-! # Native SIS with the secret, entire masks and all but one bit of each public body -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open ErrorBits (parity parity_val)
local notation "vec" => Fin pub → R

abbrev Family := Secret k → Batch k → Solver k

variable (F : Family k)

def hit (X : Batch k) (C : Challenge k) := solves k C (F s X C)

noncomputable def success :=
  expectation ($ᵗ Secret k) fun t ↦ joint k t (hit k t F)

theorem fixing :
    ∃ a : Secret k × Batch k, success k F ≤
      score k (F a.1 a.2) + (1/2:ℝ)^k + slack k := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun b : Secret k × Batch k ↦ score k (F b.1 b.2)) Finset.univ_nonempty
  refine ⟨a,?_⟩
  unfold success
  rw [← expectation_const ($ᵗ Secret k) (score k (F a.1 a.2) + (1/2:ℝ)^k + slack k)]
  apply Span.mono_E
  intro t
  refine (joint_bound k t (hit k t F)).trans (add_le_add_left (add_le_add_left ?_ _) _)
  conv_rhs => rw [← expectation_const (key t) (score k (F a.1 a.2))]
  exact Span.mono_E _ fun X ↦ ha (t,visible k X) (Finset.mem_univ _)

theorem secure (hl : Hard dimension) (B : Polynomial ℕ) (G : ∀ n, Family n)
    (hg : ∀ n u X, fits n (G n u X) (B.eval n)) :
    negligible (fun n ↦ ENNReal.ofReal (success n (G n))) := by
  choose a h using fun n ↦ fixing n (G n)
  have hs := sis_of_binary hl B (fun n ↦ G n (a n).1 (a n).2) (fun n ↦ hg n _ _)
  exact negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (h n))
    (negligible_ofReal_add (negligible_ofReal_add hs
      DiscreteGaussianTail.half_pow_negligible) slack_small)

def witness (e : vec) : System.Vec k := Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 0) e)

theorem witness_valid (X : Batch k) (hx : X ∈ support (key s)) (H : Seeds k) (A : Padding k) :
    solves k (instanceOf k s X H A) (witness k (errors k s X)) := by
  have hm : 1 < modulus k := by
    unfold modulus
    exact one_lt_pow₀ (by decide) (by unfold scale; positivity)
  let _ : Fact (1 < modulus k) := ⟨hm⟩
  refine ⟨fun h ↦ (one_ne_zero : (1:R) ≠ 0) (congrFun h (.inl ())),?_,?_⟩
  · rintro (_|i|j)
    · simpa [witness] using (centeredRepr_natCast_natAbs_le (q := modulus k) 1).trans
        (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity) : 1 ≤ E)
    · simpa [witness] using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le E)
    have hv := valid k s X hx
    rw [StoredParity.check,decide_eq_true_eq] at hv
    have hz : StoredParity.signal (native k) pub s (row j) = 0 :=
      GSWMixedRandomization.jointSignal_public _ _ j
    simpa only [StoredParity.center,Function.comp_apply,Pi.sub_apply,
      Pi.add_apply,hz,add_zero] using! hv (row j)
  funext j
  rw [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [witness,instanceOf,assemble,syndrome,vecMul,dotProduct,mul_comm]
  change (∑ i, H i j * errors k s X i) + (∑ i, errors k s X i * -H i j) = 0
  simp [mul_comm]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
