import FormalProof4FHE.LWE.GSWOneCircularNativeCodePath

/-! # Batch-dependent choices of a reversible transformation -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCode
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open NativeProtocol (undo Efficient disclosed)
open NativeBias (correlated independentMean orbitBits)
open NativeHybrid (Accurate Certified error)
open StoredParity.Circuit
open LeftoverHash (binarySubsetSum)
variable (k : ℕ) {u d m t : ℕ} {I : Type} [Fintype I]
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "glen" => NativeAux.bits k
variable {a : ℕ} {J : Type} [Fintype J]
open BooleanRestriction (depthBound fee Average sample Tape)
local notation "Free" => NativeSlice.freeCount k 1
local notation "Time" => depthBound d k
local notation "Labels" => (k+1)^4
local notation "ρ" => Tape (dimension k) (8 * depthBound d k) d
local notation "Perm" => Equiv.Perm (Bits (dimension k))

def Select (d m a : ℕ) (A : Scores) :=
  ∃ (J : Type) (_ : Fintype J) (e : J → Perm) (p : J → Obs → ℝ) (B : J → Scores),
    Fintype.card J ≤ 2^a ∧ (∀ j X, 0 ≤ p j X) ∧ (∀ X, ∑ j, p j X = 1) ∧
    (∀ j X, Average m d (B j X)) ∧
    (∀ X s, A X s = ∑ j, p j X * B j X ((e j).symm s))

theorem weighted {f : Bits u → ℝ} (p : ℝ) (h : Expanded t f) :
    Expanded t (fun x ↦ p * f x) := by
  obtain ⟨a,he⟩ := h
  exact ⟨fun y ↦ p * a y,fun x ↦ by simp [he,Finset.mul_sum,mul_assoc]⟩

theorem uniform_perm {σ : I → Bits u → Ks} (h : NativeSlice.Uniform σ) (e : Perm) :
    NativeSlice.Uniform (fun p ↦ e ∘ σ p) := by
  intro F
  exact (Fintype.expect_equiv e (F ∘ e) F (fun _ ↦ rfl)).symm.trans (h (F ∘ e))

theorem rank_space (d : ℕ) :
    ∀ᶠ i in atTop, (2 * NativeSlice.freeCount i 1 + 1)^depthBound d i *
      2^(NativeAux.bits i + 2*(i+(i+1)^4)) ≤ 2^(NativeSlice.freeCount i 1) := by
  let P : Polynomial ℕ := 4 * (Polynomial.X+1)^5 + 1
  filter_upwards [BooleanRestriction.depth_space d 1,
    NativeSlice.vanishing_fraction 1 1,eventually_polynomial_lt P] with i ht hu hm
  rw [one_mul] at ht hu
  have hd : depthBound d i ≤ i+1 :=
    (Nat.le_self_pow (by omega : d+1 ≠ 0) _).trans ht
  have hx : 2 * NativeSlice.freeCount i 1 + 1 ≤ 2^i := by
    rw [dim_formula] at hu
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] at hm
    omega
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h0 : i * depthBound d i ≤ (i+1)^4 := by
    calc
      _ ≤ (i+1)*(i+1) := Nat.mul_le_mul (Nat.le_succ _) hd
      _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have h1 := Nat.le_self_pow (by decide : 4 ≠ 0) (i+1)
  unfold NativeSlice.freeCount
  omega

theorem select_pieces {A : Scores} (h : Select k d m Labels A)
    (hn : Free ≤ N) (hr : Free * ((2*(8*Time)+1)^d * Time) ≤ N)
    (hb : (2*Free+1)^Time * 2^(glen + 2*(k+Labels)) ≤ 2^Free) :
    Pieces k A (fee d m k) := by
  obtain ⟨J,hJ,e,p,B,hc,hp,hs,hf,he⟩ := h
  have ht := BooleanRestriction.depth_lower d k
  have hl : 0 < 8*Time := by omega
  let σ := sample (L := 8*Time) (d := d) hn
  let F := fun j X s ↦ p j X * B j X ((e j).symm s)
  refine ⟨Labels,Free,J,(Ks × ρ),hJ,inferInstance,inferInstance,
    fun j i ↦ e j ∘ σ i,F,fun j X ↦ p j X * fee d m k,hc,
    fun j i ↦ (e j).injective.comp (sample_inj hn i),
    fun j ↦ uniform_perm k (BooleanRestriction.sample_uniform hn) (e j),
    ?_,he,fun X ↦ by rw [← Finset.sum_mul,hs,one_mul]⟩
  intro j
  have hp1 (X) : p j X ≤ 1 :=
    (Finset.single_le_sum (f := fun i ↦ p i X) (fun i _ ↦ hp i X)
      (Finset.mem_univ j)).trans_eq (hs X)
  choose G hg hu hbnd hgaps using fun X ↦ expansion (hf j X) hn hr hl le_rfl ht
  let W := fun c i X x ↦ p j X * G X c i x
  have hw (c : ℝ) (hc : |c| ≤ 1) (i) : Low k Labels (W c i) := by
    constructor
    · intro X x
      unfold W
      rw [abs_mul,abs_of_nonneg (hp j X)]
      exact (mul_le_of_le_one_right (hp j X) (hu X c hc i x)).trans (hp1 X)
    · exact (Nat.mul_le_mul_right _ (expanded_rank (W c i)
        (fun X ↦ weighted _ (hg X c i)))).trans hb
  refine ⟨W 0,W 1,hw _ (by norm_num),hw _ (by norm_num),?_,?_⟩
  · intro i X x
    simp only [F,W,Function.comp_apply,Equiv.symm_apply_apply]
    exact ⟨mul_le_mul_of_nonneg_left (hbnd X i x).1 (hp j X),
      mul_le_mul_of_nonneg_left (hbnd X i x).2 (hp j X)⟩
  · intro X
    simp only [W,← mul_sub,← Finset.mul_expect]
    apply mul_le_mul_of_nonneg_left _ (hp j X)
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ hgaps X x

theorem selected_original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (d : ℕ) (B : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, Select i d (B.eval i) ((i+1)^4) (orbitBits i (undo i (D i)))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply sum_original hl P D hd _ (BooleanRestriction.fee_negligible d B)
  filter_upwards [h,NativeSlice.vanishing_fraction 1 1,BooleanRestriction.fits d,rank_space d]
    with i hi hn hr hb
  rw [one_mul] at hn
  exact select_pieces i hi hn hr hb

theorem encoded_original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (d : ℕ) (B : Polynomial ℕ)
    (e : ∀ i, Equiv.Perm (Bits (dimension i)))
    (h : ∀ᶠ i in atTop, ∀ X, Average (B.eval i) d
      (fun x ↦ orbitBits i (undo i (D i)) X (e i x))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply selected_original hl P D hd d B
  filter_upwards [h] with i hi
  exact ⟨Unit,inferInstance,fun _ ↦ e i,fun _ _ ↦ 1,
    fun _ X x ↦ orbitBits i (undo i (D i)) X (e i x),
    by simp; exact one_le_pow₀ (by decide),fun _ _ ↦ zero_le_one,by simp,fun _ ↦ hi,by simp⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCode
