import FormalProof4FHE.LWE.GSWOneCircularProjectionFibersCount
import FormalProof4FHE.LWE.GSWOneCircularNativeMeasureLabels
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitSupport

/-! # Simultaneous displacements of one fresh error vector -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedErrors
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open HelperEntropy (Projection Image Base Observation displacement charge)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse (support_mono)

/-! ## Exact support of bounded interval samples after at least one try -/

section

variable {q r t b l : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "ERR" => ProbComp.sampleIID l (UniformInterval.sample q r t)
local notation "Body" => Fin l → ZMod q
local notation "mag" => LatticeCrypto.centeredRepr

open BoundedUniform

theorem all_tickets {n : ℕ} [NeZero n] (ht : 0 < t) (i : Fin n) :
    i ∈ support (sampleFin n t) := by
  cases t with
  | zero => contradiction
  | succ t =>
    let a : Fin (2^ticketWidth n) := ⟨i.val,i.isLt.trans (tickets_lt_capacity n)⟩
    have h : a ∈ support (drawBits (ticketWidth n)) := by
      rw [mem_support_iff,probOutput_congr (rfl : a = a) (evalDist_drawBits _),← mem_support_iff]
      simp
    rw [sampleFin,mem_support_bind_iff]
    exact ⟨a,h,by simp [a]⟩

theorem within (ht : 0 < t) (e : Q) (he : (mag e).natAbs ≤ r) :
    e ∈ support (UniformInterval.sample q r t) := by
  let a : Fin (2*r+1) := ⟨(mag e + r).toNat,by omega⟩
  have he' : ((a.val:ℤ) - r) = mag e := by dsimp [a]; omega
  rw [UniformInterval.sample,support_map]
  refine ⟨a,all_tickets ht a,?_⟩
  calc
    _ = (((a.val:ℤ) - r : ℤ) : Q) := by simp [UniformInterval.value]
    _ = e := by rw [he',← LatticeCrypto.centeredRepr_intCast]

theorem in_product (e : Body) :
    e ∈ support ERR ↔ ∀ i, e i ∈ support (UniformInterval.sample q r t) := by
  simp only [mem_support_iff,ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,
    Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const]

theorem centered_bounds (ht : 0 < t) (e : Body) :
    e ∈ support ERR ↔ ∀ i, (mag (e i)).natAbs ≤ r := by
  rw [in_product]
  exact ⟨fun h i ↦ UniformInterval.sample_support_centered_bound _ _ _ _ (h i),
    fun h i ↦ within ht _ (h i)⟩

omit [NeZero q] in
theorem no_wrap (hq : 3*r+1 < q) (x : Q) (hx : (mag x).natAbs ≤ r) (a : ℤ)
    (ha : a.natAbs ≤ r+1) (h : (mag (x + (a:Q))).natAbs ≤ r) :
    mag (x + (a:Q)) = mag x + a := by
  have he : ((mag (x+(a:Q)) : ℤ) : Q) = ((mag x + a : ℤ) : Q) := by
    rw [Int.cast_add,← LatticeCrypto.centeredRepr_intCast,← LatticeCrypto.centeredRepr_intCast]
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm

/-- Every displacement in the box preserves membership of this same
error tape in the support of the original interval sampler. -/
def Robust (r t b : ℕ) (e : Body) :=
  ∀ v : Body, (∀ j, (mag (v j)).natAbs ≤ b) →
    e - v ∈ support (ProbComp.sampleIID l (UniformInterval.sample q r t))

def ends (b r : ℕ) (j : Bool) : ℤ := if j then min b (r+1) else -((min b (r+1) : ℕ):ℤ)

theorem ends_small (j : Bool) :
    (mag ((ends b r j : ℤ) : Q)).natAbs ≤ b := by
  apply (centeredRepr_intCast_natAbs_le _).trans
  cases j <;> simp [ends] <;> omega

theorem interval (ht : 0 < t) (hq : 3*r+1 < q)
    {e : Body} (he : e ∈ support ERR)
    (hg : ∀ j, (fun i ↦ e i + (ends b r j : Q)) ∈ support ERR) :
    Robust r t b e := by
  intro v hv
  apply (centered_bounds ht _).mpr
  intro i
  have hx := (centered_bounds ht _).mp he i
  have ha (j) : (mag (e i) + ends b r j).natAbs ≤ r := by
    have hy := (centered_bounds ht _).mp (hg j) i
    have hz : (ends b r j).natAbs ≤ r+1 := by cases j <;> simp [ends] <;> omega
    rw [← no_wrap hq _ hx _ hz hy]
    exact hy
  have hl := ha false
  have hu := ha true
  simp only [ends,Bool.false_eq_true,ite_false,ite_true] at hl hu
  have hj := hv i
  rw [Pi.sub_apply,show e i - v i = ((mag (e i) - mag (v i) : ℤ) : Q) by
    rw [Int.cast_sub,← LatticeCrypto.centeredRepr_intCast,← LatticeCrypto.centeredRepr_intCast]]
  exact (centeredRepr_intCast_natAbs_le _).trans (by omega)

end

/-! ## A single pair of boundary events for all possible shifts -/

section

variable {q r t b l : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "ERR" => ProbComp.sampleIID l (UniformInterval.sample q r t)
local notation "Body" => Fin l → ZMod q
local notation "mag" => LatticeCrypto.centeredRepr

theorem moved (v : Body) (hv : ∀ i, (mag (v i)).natAbs ≤ b) :
    (expectation ERR fun e ↦ flag (e+v ∉ support ERR)) ≤ Reduction.loss l r t b := by
  let F : (Body) → ProbComp Bool := fun x ↦ pure (decide (x ∉ support ERR))
  have he := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (flood r t b 0 v hv F)
  have hz : (expectation ERR fun e ↦ flag (e ∉ support ERR)) ≤ 0 := by
    refine le_trans (b := expectation ERR fun _ ↦ (0:ℝ)) (support_mono _ ?_) ?_
    · exact fun e he ↦ by simp [flag,he]
    simp [expectation]
  simp only [zero_add,F,PartialSearch.event,Amplify.pure_flag,
    decide_eq_true_eq,add_comm v] at he
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans he)).trans
    (add_le_of_nonpos_right hz)

theorem simultaneous (ht : 0 < t) (hq : 3*r+1 < q) (b : ℕ) :
    (expectation ERR fun e ↦ flag (¬ Robust r t b e)) ≤
      Reduction.loss l r t b + Reduction.loss l r t b := by
  let bad := fun (j : Bool) (e : Body) ↦
    flag (e + (fun _ ↦ (ends b r j : Q)) ∉ support ERR)
  have hc (j : Bool) : expectation ERR (bad j) ≤ Reduction.loss l r t b :=
    moved _ (fun _ ↦ ends_small _)
  refine le_trans (b := expectation ERR fun e ↦ bad false e + bad true e)
    (support_mono _ ?_) ?_
  · intro e he
    have hh : (¬Robust r t b e) →
        e + (fun _ ↦ (ends b r false : Q)) ∉ support ERR ∨
        e + (fun _ ↦ (ends b r true : Q)) ∉ support ERR := by
      intro hn
      by_contra! ha
      exact hn (interval ht hq he (by intro j; cases j; exact ha.1; exact ha.2))
    unfold bad flag
    split_ifs <;> norm_num
    tauto
  rw [expectation_add]
  exact add_le_add (hc false) (hc true)

end

/-! ## Controlling the whole family by two charges -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "W" => wideRadius k

theorem native_room (hk : 2 ≤ k) : 3*W+1 < modulus k := by
  rw [← radius_eq k (by omega)]
  have hr : 0 < W := by unfold wideRadius weight radius; positivity
  have h : 2^3 ≤ (2:ℕ)^scale k :=
    Nat.pow_le_pow_right (by decide) (by unfold scale; omega)
  exact lt_of_lt_of_le (by norm_num; omega) (Nat.mul_le_mul_right W h)

theorem all_shifts (hk : 2 ≤ k) :
    (expectation Noise fun e ↦ flag (¬ Robust (wideRadius k) (retries k)
      (displacement k) e)) ≤ HelperEntropy.charge k + HelperEntropy.charge k :=
  simultaneous (l := M) (t := retries k) (by unfold retries scale; positivity) (native_room k hk) _

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedErrors
