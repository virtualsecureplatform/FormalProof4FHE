import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCyclePadding

/-! # Constant-loss comparison for every length past a fixed threshold -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


section Moment
variable {B : Type} [Fintype B] [Nonempty B] {X : Type} [AddCommGroup X] (T : B → X)

theorem insert_extra {d : ℕ} {w : X} (h : Reach T d w) (t : ℕ)
    (ht : 2*d*Fintype.card B ≤ t+1) (F : X → ℝ) (hf : ∀ y, (F y)^2 = F y)
    (m : ℕ) (hm : d*t ≤ m) (x : X) :
    (heat T F m (x+w))^2 ≤ 2 * heat T F (m+d) x := by
  induction m, hm using Nat.le_induction generalizing x with
  | base => simpa only [mul_add,mul_one] using insert_many T h t ht F hf x
  | succ m _ ih =>
    rw [Nat.succ_add,heat,heat,Finset.mul_expect]
    apply (jensen_sq _).trans
    apply Finset.expect_le_expect
    intro i _
    rw [add_right_comm]
    exact ih _

end Moment

theorem square_mean {X : Type} [Fintype X] (p : ProbComp X) (g : X → ℝ) :
    (expectation p g)^2 ≤ expectation p (fun x ↦ (g x)^2) := by
  let m := expectation p g
  have he : expectation p (fun x ↦ (2*m)*g x - m^2) ≤ expectation p (fun x ↦ (g x)^2) := by
    exact Span.mono_E _ fun x ↦ by linarith [sq_nonneg (g x - m)]
  rw [SquaredBias.expectation_sub,expectation_const_mul,expectation_const] at he
  unfold m at he
  linarith

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

variable (f : Guess k)
local notation "src" => Correction.source k

def threshold := slots k * (2 * slots k * nSq)

theorem idempotent (hk : 7 ≤ k) (z : Piv) : project k (project k z) = project k z := by
  rw [project,dite_eq_left hk]
  exact fixed _ _ _ (reduce_neutral _ _ _)

theorem compare_hit (hk : 7 ≤ k) (m : ℕ) (hm : threshold k ≤ m) (x : Sample k) (a : Piv)
    (ha : Reach T (slots k) (a + project k (sig x.1))) :
    (expectation (path T m) (hitAt k f x))^2 ≤
      2 * expectation (path T (m + slots k))
        (fun z ↦ hitAt k f x (project k (z - a - sig x.1))) := by
  let G := fun z ↦ hitAt k f x (project k z)
  have hg (z) : (G z)^2 = G z := by unfold G hitAt reward; split <;> norm_num
  have he := insert_extra T ha (2 * slots k * nSq) (by
    rw [Fintype.card_prod,Fintype.card_fin]; omega) G hg m hm (-(a + project k (sig x.1)))
  rw [neg_add_cancel] at he
  unfold G at he
  rw [heat_project T _ (direction_project k),map_zero,heat_law,heat_law] at he
  simp only [zero_add,map_add,map_neg,idempotent k hk] at he
  simp only [map_sub]
  convert he using 3
  funext z
  congr 1
  abel

theorem constant_loss (hk : 7 ≤ k) (m : ℕ) (hm : threshold k ≤ m) {ε : ℝ}
    (h : ∀ w, expectation src (fun x ↦ Affine.response k f x w) ≤ ε) :
    (recoveryAt k f m)^2 ≤ 2 * (((N+1:ℕ):ℝ)*ε) := by
  obtain ⟨a,ha⟩ := common k hk
  let p := path T (m + slots k)
  let C := expectation p (fun z ↦ expectation src
    (fun x ↦ hitAt k f x (project k (z - a - sig x.1))))
  have hc : C ≤ ((N+1:ℕ):ℝ)*ε := by
    rw [← expectation_const p (((N+1:ℕ):ℝ)*ε)]
    exact Span.mono_E _ fun z ↦ peeled_hit k f hk (z-a) h
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
  unfold recoveryAt C
  simp_rw [hit_law]
  rw [Public.swap,Public.swap p,← expectation_const_mul]
  apply (square_mean _ _).trans
  exact Span.mono_E _ fun x ↦ compare_hit k f hk m hm x a (ha x.1)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
