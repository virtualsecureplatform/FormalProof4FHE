import FormalProof4FHE.LWE.GSWOneCircularDiscTrialsCriterion

/-! # Trial parameters at every fixed density below one -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscVertices
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open SparseClique (supports)

open CleanTrials (rate valid)

open StableRecords (order)
open FreeSet (rounds)
open PrecisionBudget (span)
open PhaseTrials (first)
open DiscTangent (Supports)
open DiscChecks (Discount)
open DiscClip (slack)
open DiscTrials (Feasible)

/-! ## Separating the sampling probability from the phase cost -/

section
noncomputable def toll (r : ℕ) (a θ : ℝ) := 2/a + slack (2^(r+1)) θ

noncomputable def rate (r : ℕ) (a θ w : ℝ) := toll r a θ + θ*w

structure Rates (p : ℝ) where
  w : ℝ
  r : ℕ
  θ : ℝ
  a : ℝ
  ρ : ℝ
  q : ℝ
  l : ℝ
  c : ℕ
  d : ℕ
  hw : 0 < w
  hw' : w < 1
  ha : 1 ≤ a
  sep : DyadicProbe.Separated r θ
  valid : Discount (toll r a θ) θ
  pos : 0 < rate r a θ w
  first : rate r a θ w < ρ
  second : ρ < q
  third : q < l
  last : l < w
  pair : p + l ≤ 1
  up : 4 ≤ (q/ρ)^c
  down : 4 ≤ (ρ/rate r a θ w)^c
  gates : 1/ρ ≤ 2^d

theorem phases {w : ℝ} (hw : 0 < w) (hu : w < 1) :
    ∃ r θ a, 1 ≤ a ∧ DyadicProbe.Separated r θ ∧ Discount (toll r a θ) θ ∧
      0 < rate r a θ w ∧ rate r a θ w < w := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (1/w) (by norm_num : (1:ℝ) < 2)
  obtain ⟨θ,hs⟩ := DyadicProbe.separation r
  have ht := hs.1
  have h₁ : 0 < 1-θ := sub_pos.mpr hs.2.1
  have h₂ : 1/((2:ℝ)^(r+1)) < w := by
    rw [div_lt_iff₀ (by positivity),pow_succ]
    have := (div_lt_iff₀ hw).mp hr
    nlinarith
  have h₃ : slack (2^(r+1)) θ < (1-θ)*w := by
    unfold slack
    push_cast
    simpa only [← mul_div_assoc,mul_one] using mul_lt_mul_of_pos_left h₂ h₁
  let v := (1-θ)*w - slack (2^(r+1)) θ
  have hv : 0 < v := sub_pos.mpr h₃
  let a := 1+4/v
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hb : 2/a < v := by
    rw [div_lt_iff₀ (by linarith : 0 < a)]
    unfold a
    rw [mul_add,mul_div_cancel₀ _ hv.ne']
    linarith
  have he : toll r a θ < (1-θ)*w := by unfold toll; linarith only [hb]
  have hp : 0 < toll r a θ := by
    have h := (DiscClip.slack_range (by positivity : 0 < 2^(r+1)) hs.2.1.le).1
    unfold toll
    positivity
  refine ⟨r,θ,a,ha,hs,⟨hp.le,ht,?_⟩,add_pos_of_pos_of_nonneg hp (by positivity),?_⟩
  · linarith only [he,mul_lt_of_lt_one_right h₁ hu]
  unfold rate
  linarith only [he]

theorem rates {p : ℝ} (hp : p < 1) : Nonempty (Rates p) := by
  obtain ⟨w,hw,hu⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr hp))
  rw [lt_min_iff] at hu
  obtain ⟨r,θ,a,ha,hs,hv,h₀,he⟩ := phases hw hu.1
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between he
  obtain ⟨q,hq,hq'⟩ := exists_between hρ'
  obtain ⟨l,hl,hl'⟩ := exists_between hq'
  have h : 1 < min (q/ρ) (ρ/rate r a θ w) :=
    lt_min ((one_lt_div (h₀.trans hρ)).mpr hq) ((one_lt_div h₀).mpr hρ)
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt 4 h
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1/ρ) (by norm_num : (1:ℝ) < 2)
  exact ⟨⟨w,r,θ,a,ρ,q,l,c,d,hw,hu.1,ha,hs,hv,h₀,hρ,hq,hl,hl',by linarith,
    hc.le.trans (pow_le_pow_left₀ (by linarith) (min_le_left _ _) _),
    hc.le.trans (pow_le_pow_left₀ (by linarith) (min_le_right _ _) _),hd.le⟩⟩

end

/-! ## Logarithmic samples with a separate hidden block -/

section
variable {p : ℝ} (R : Rates p) (z k : ℕ)
local notation "L" => span k
local notation "m" => amount k
local notation "u" => ((z+3)*(span k+1))
local notation "n" => order R.c z k
local notation "v" => rate R.r R.a R.θ R.w

noncomputable def tries : ℕ := ⌈(1/R.ρ)^n⌉₊

noncomputable def limit : Polynomial ℕ :=
  ((2*(Polynomial.X+1))^(R.c*(z+3)))^R.d

theorem fits (c z : ℕ) : ∀ᶠ i in atTop, PhaseBudget.Fits i (order c z i) := by
  filter_upwards [FreeSet.ready,StableRecords.length c z,
    FreeSet.growing.eventually (eventually_ge_atTop (4*c*(z+3)))] with i hi ho hg
  have h' : rounds i ≤ amount i := by
    unfold amount
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) (rounds i)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hl := hi.2.1.trans (h'.trans hi.2.2)
  refine ⟨by omega,?_⟩
  have he := Nat.mul_le_mul (show span i+1 ≤ 2*span i by omega) (hg.trans h')
  unfold order
  nlinarith only [he]

theorem supports : ∀ᶠ i in atTop,
    Supports i R.r R.w (v^order R.c z i) (order R.c z i + amount i) := by
  filter_upwards [PhaseBudget.ready R.ha,fits (R.c+1) z] with i hi ho
  let S := (Finset.univ : Finset (Fin (order R.c z i))).map (Fin.castAddEmb (amount i))
  have hs : S.card = order R.c z i := by simp [S]
  refine ⟨R.hw.le,R.hw'.le,?_,R.a,R.θ,S,hi,R.sep,R.valid,by rw [hs],?_⟩
  · have hh : order R.c z i + amount i ≤ order (R.c+1) z i := by
      have hm := hi.1.2.2
      unfold order
      nlinarith
    exact ⟨hh.trans ho.1,(Nat.mul_le_mul_left _ hh).trans ho.2⟩
  rw [hs]
  exact le_rfl

theorem count : tries R z k ≤ (limit R z).eval k := by
  have hρ := R.pos.trans R.first
  have hp : tries R z k ≤ (2^R.d)^n := Nat.ceil_le.mpr
    ((pow_le_pow_left₀ (by positivity) R.gates _).trans (by norm_cast))
  refine hp.trans ?_
  simp only [limit,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  rw [← pow_mul,mul_comm R.d n,pow_mul]
  exact Nat.pow_le_pow_left (StableVertices.trial_limit R.c z k) _

theorem cushion {b : ℝ} (h : PhaseBudget.Ready k b) :
    b^m ≤ (2:ℝ)^u := by
  have hh : (k+1:ℝ) ≤ 2^(L+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le
  refine (pow_le_pow_right₀ h.2.2.1 (by omega : m ≤ 36*m)).trans
    (h.2.2.2.trans (hh.trans ?_))
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))

end

/-! ## Enough trials at every inverse polynomial precision -/

section
variable {p : ℝ} (R : Rates p) (z k : ℕ)
local notation "m" => amount k
local notation "u" => ((z+3)*(span k+1))
local notation "n" => order R.c z k
local notation "v" => rate R.r R.a R.θ R.w

theorem trials (hk : PhaseBudget.Ready k (1/R.q)) (hr : R.r ≤ u) :
    (2:ℝ)^u ≤ tries R z k * R.q^(n+m) ∧
    (tries R z k:ℝ) * (2^R.r * v^n) ≤ 2/((2:ℝ)^u) := by
  have hρ := R.pos.trans R.first
  have ha := R.pos
  have hq := hρ.trans R.second
  have hh := R.second.trans (R.third.trans (R.last.trans R.hw'))
  have ht : (tries R z k:ℝ) ≤ 2*(1/R.ρ)^n := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (1/R.ρ)^n)).le
    have hu : 1 ≤ (1/R.ρ)^n := one_le_pow₀ ((one_le_div hρ).mpr hh.le)
    unfold tries
    linarith
  have h₁ : (2:ℝ)^u * 2^u ≤ (R.q/R.ρ)^n := by
    rw [← mul_pow,show (2:ℝ)*2 = 4 by norm_num,order,pow_mul _ R.c]
    exact pow_le_pow_left₀ (by norm_num) R.up _
  have h₂ : (2:ℝ)^u * 2^u ≤ (R.ρ/v)^n := by
    rw [← mul_pow,show (2:ℝ)*2 = 4 by norm_num,order,pow_mul _ R.c]
    exact pow_le_pow_left₀ (by norm_num) R.down _
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
      (by positivity : 0 ≤ R.q^(n+m)))
    rw [pow_add,← mul_assoc,← mul_pow,one_div,inv_mul_eq_div]
    have h := (mul_le_mul_of_nonneg_left (cushion z k hk) (by positivity : 0 ≤ (2:ℝ)^u)).trans h₁
    rw [div_pow,one_pow,← mul_div_assoc,mul_one] at h
    exact (div_le_iff₀ (by positivity)).mp h
  have he := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr) (by positivity : 0 ≤ (2:ℝ)^u)).trans h₂
  have hh' : (1/R.ρ)^n * v^n ≤ 1 / ((2:ℝ)^u * 2^R.r) := by
    refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) he)
    rw [← mul_pow,← _root_.one_div_pow,one_div_div,one_div,inv_mul_eq_div]
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (2:ℝ)^R.r * v^n)).trans ?_
  calc
    _ = (2 * 2^R.r) * ((1/R.ρ)^n * v^n) := by ring
    _ ≤ (2 * 2^R.r) * (1 / ((2:ℝ)^u * 2^R.r)) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by field_simp

theorem feasible : Feasible R.r R.w R.q := by
  intro z
  refine ⟨limit R z,?_⟩
  have hq := (R.pos.trans R.first).trans R.second
  have h₁ := (one_le_div hq).mpr (R.third.trans (R.last.trans R.hw')).le
  filter_upwards [supports R z,PhaseBudget.ready h₁,
    FreeSet.growing.eventually (eventually_ge_atTop R.r)] with i hi hk hr
  refine ⟨_,tries R z i,_,hi,count R z i,trials R z i hk ?_⟩
  have hh : R.r ≤ span i := hr.trans (Nat.log_le_self 2 _)
  exact hh.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega)))

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscVertices
