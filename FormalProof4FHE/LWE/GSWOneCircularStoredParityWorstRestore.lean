import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPrior

/-! # Recovering the full secret when exterior bits vanish -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical


open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Correction.Affine (Body)
open Correction.Affine.Rigidity.Public (verify)
open IntervalCover.Circuit.Gates.Validation (checkPoly check_eval deterministic)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (point_mix)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)


local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

variable {r : ℕ → ℕ} (e : LayoutAt r k) (b : Bits (dimension k - r k))
local notation "Ext" => Masks (modulus k) (dimension k - r k) M
local notation "L" => HalfAt r k


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval queryCost)
local notation "off" => (fun _ : Fin (dimension k - r k) ↦ false)
local notation "read" => unpack (native k) (publicSamples k)
local notation "W" => width k

def projectKey (v : View k) : L :=
  let X := read v
  (fun i j ↦ X.1 (e (.inl i)) j + Restriction.shift e g PP off (e (.inl i)) j,
    X.2 + Layout.cross g N PP (known e off))

def restore (D : Decoder r k) : Guess k := fun v ↦
  Restriction.join e Bool (D (projectKey k e v),off)

theorem project_extend (B : Ext) (x : L) :
    projectKey k e (save (Restriction.extend e g PP off B x)) = x := by
  have hz : (binaryEmbed off : Fin (N - r k) → R) = 0 := by
    funext i
    simp [binaryEmbed]
  unfold projectKey unpack
  rw [readView_storeTranscript]
  apply Prod.ext
  · ext i j
    simp [Restriction.extend]
    change Sum.elim x.1 B (e.symm (e (.inl i))) j = x.1 i j
    rw [e.symm_apply_apply]
    rfl
  · simp [Restriction.extend,hz]

theorem restore_score (D : Decoder r k) (s : Bits (r k)) :
    score k (restore k e D) (Restriction.join e Bool (s,off)) = innerScore k e D s := by
  rw [score_correct,face_law]
  conv_rhs => rw [← Finset.expect_const (s := Finset.univ (α := Ext))
    Finset.univ_nonempty (innerScore k e D s)]
  apply Finset.expect_congr rfl
  intro B _
  rw [Extrapolate.score,PartialSearch.event,innerScore,← RandomCheck.indicator,
    expectation_map,innerKey,expectation_map]
  apply congrArg (expectation _)
  funext x
  simp only [onHalf,Tangent.Clique.Direct.Reorder.Block.Fixed.shifted,liftObserver,
    ← add_assoc,← pad_sum,correctOn,restore]
  rw [exterior_eq,project_extend]
  by_cases h : D (x + internal k e s) = s <;> simp [probOutput_pure,h]

theorem project_gates :
    Builds (StoredParity.Circuit.wires k)
      (pull (projectKey k e) (batch (modulus k) (r k) M W)) ((r k+1)*M*W*adder W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hu : BatchSize (StoredParity.Circuit.wires k) W read 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
    intro j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨(none,j,u),rfl⟩,rfl⟩
  apply bundle
  constructor
  · intro i j
    exact (plus hq (hu.mask (e (.inl i)) j)
      (constant (Restriction.shift e g PP off (e (.inl i)) j))).budget (by omega)
  intro j
  exact (plus hq (hu.body j) (constant (Layout.cross g N PP (known e off) j))).budget (by omega)

theorem restore_size (P : Polynomial ℕ) (D : Decoder r k) (hd : innerFits k D (P.eval k)) :
    Fits k (restore k e D) ((queryPoly P).eval k) := by
  intro i
  have hn : r k ≤ N := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  rw [query_eval]
  unfold queryCost
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u with
  | inl j =>
    have ht := (hd j).subst (projectKey k e)
    unfold pull at ht
    rw [Set.image_singleton] at ht
    simp only [restore,Restriction.join,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Sum.elim_inl]
    exact ((project_gates k e).series ht).budget (by apply Nat.le_succ_of_le; gcongr)
  | inr j =>
    simp only [restore,Restriction.join,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Sum.elim_inr]
    exact (Builds.constant _ false).budget (Nat.zero_le _)

theorem restore_bound (D : Decoder r k) :
    innerWins k e D ≤ (2:ℝ)^(N - r k) * wins k (restore k e D) := by
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← Fintype.expect_equiv (Restriction.join e Bool)
      (fun x ↦ score k (restore k e D) (Restriction.join e Bool x))
      (score k (restore k e D)) (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  let v := fun b : Bits (dimension k - r k) ↦
    𝔼 s, score k (restore k e D) (Restriction.join e Bool (s,b))
  have hv (b) (_ : b ∈ Finset.univ) : 0 ≤ v b :=
    Finset.le_expect Finset.univ_nonempty (fun s _ ↦ (bounds k _ _).1)
  have he : innerWins k e D = v off := by
    unfold innerWins v
    simp_rw [restore_score]
  rw [he]
  refine (Finset.single_le_sum hv (Finset.mem_univ off)).trans ?_
  change ∑ b, v b ≤ _ * 𝔼 b, v b
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
