import FormalProof4FHE.LWE.GSWOneCircularNativeMenuSecurity

/-! # Security from the sum of column carry probabilities -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBand
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (address relevant upperPart reserve expose)
open NativeRedact (change coarse cost)
open NativeMenu (volume patterns)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW

/-! ## The columns and sizes of nonzero high product increments -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

variable (T : Finset (Fin (dimension k)))

local notation "Domain" => Fin (count k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

def level (c : Domain) := match address k c with
  | some a => a.2.2.val
  | none => 0

theorem level_le (c : Domain) : level k c ≤ width k := by
  unfold level
  cases address k c with
  | none => exact Nat.zero_le _
  | some a => exact a.2.2.isLt.le

theorem support (s : Ks) (c : Domain) (h : upperPart k T s c ≠ 0) :
    ∃ (i j : Fin N) (d : Level), i ∈ T ∧ j ∈ T ∧ i ≠ j ∧ cutoff k ≤ d.val ∧
      c = levelRow k (i,j.succ) d ∧ upperPart k T s c = -((2:R)^d.val) := by
  revert h
  unfold count errorCount at c
  refine Fin.addCases (fun i h ↦ (h (NativeHints.upper_public k T s i)).elim)
    (fun u ↦ ?_) c
  have ha (i : Fin N) (j : Fin (N+1)) (l : Level)
      (hx : upperPart k T s (levelRow k (i,j) l) ≠ 0) :
      ∃ (a b : Fin N) (d : Level), a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ cutoff k ≤ d.val ∧
        levelRow k (i,j) l = levelRow k (a,b.succ) d ∧
          upperPart k T s (levelRow k (i,j) l) = -((2:R)^d.val) := by
    have hi : NativeHints.internal k T (i,j) := by
      by_contra hi
      exact hx (NativeHints.upper_elsewhere k T s _ l hi)
    cases j using Fin.cases with
    | zero => simp [NativeHints.internal] at hi
    | succ j =>
      simp [NativeHints.internal] at hi
      obtain ⟨hi,hj,hij⟩ := hi
      have hu := NativeHints.upper_pair k T s i j l hi hj hij
      split at hu
      · rename_i hw
        exact ⟨i,j,l,hi,hj,hij,hw.1,rfl,hu⟩
      exact (hx hu).elim
  let a := selfKeyPosition N Wg u
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = u := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  have hz := ha a.1 a.2.1 a.2.2
  simp only [levelRow,he] at hz
  exact hz

theorem shift (s : Ks) (c : Domain) :
    upperPart k T s c = 0 ∨ upperPart k T s c = -((2:R)^level k c) := by
  by_cases h : upperPart k T s c = 0
  · exact .inl h
  obtain ⟨i,j,d,_,_,_,_,rfl,hu⟩ := support k T s c h
  right
  simpa only [level,NativeHints.address_pair] using hu

end

/-! ## A separate omission length for each selected product word -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Domain" => Fin (count k)
local notation "Columns" => Finset (Fin (count k))
local notation "Pattern" => Fin (count k) → ℕ

local notation "Widths" => Fin (count k) → ℕ

def read (J : Columns) (g : Widths) (b : Body) : Pattern := fun c ↦
  if c ∈ J then coarse (2^level k c) (2^g c) (b c) else 0

def choices (J : Columns) (g : Widths) (c : Domain) (x : R) : Finset ℕ :=
  let F := coarse (2^level k c) (2^g c)
  if c ∈ J then {F (x + -((2:R)^level k c)),F x} else {0}

theorem mean (g : Widths) (c : Domain) :
    (𝔼 x, ((choices k Finset.univ g c x).card:ℝ)) ≤ 1 + (1/2:ℝ)^g c := by
  let z := -((2:R)^level k c)
  let h := 2^level k c
  let m := 2^g c
  have he (x : R) (_ : x ∈ Finset.univ) :
      ((choices k Finset.univ g c x).card:ℝ) ≤ 1 + change h m z x := by
    change ((if c ∈ Finset.univ then
      ({coarse h m (x + z),coarse h m x} : Finset ℕ) else {0}).card:ℝ) ≤ _
    rw [ite_eq_left (Finset.mem_univ c)]
    rw [change]
    split
    · rename_i hx
      simp [hx]
    rw [← Nat.cast_one («R» := ℝ),← Nat.cast_add]
    exact Nat.cast_le.mpr (by
      simpa only [Finset.card_singleton] using
        Finset.card_insert_le (coarse h m (x+z)) {coarse h m x})
  refine (Finset.expect_le_expect he).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (NativeRedact.powers (show modulus k = 2^width k by unfold modulus; rfl)
    (level_le k c) z (.inr (.inr rfl)))

theorem subset (J : Columns) (g : Widths) (b : Body) :
    patterns k T (read k J g) b ⊆ Fintype.piFinset (fun c ↦ choices k J g c (b c)) := by
  intro x hx
  obtain ⟨s,rfl⟩ := (NativeMenu.mem_patterns k T).mp hx
  apply Fintype.mem_piFinset.mpr
  intro c
  by_cases h : c ∈ J
  · rcases shift k T s c with ht|ht <;> simp [read,choices,h,ht]
  simp [read,choices,h]

theorem product (J : Columns) (g : Widths) :
    volume k T (read k J g) ≤ ∏ c ∈ J, (1 + (1/2:ℝ)^g c) := by
  let f := fun c x ↦ ((choices k J g c x).card:ℝ)
  calc
    _ ≤ 𝔼 b : Body, ∏ c, f c (b c) := by
      refine Finset.expect_le_expect fun b _ ↦ ?_
      have h := Finset.card_le_card (subset k T J g b)
      rw [Fintype.card_piFinset] at h
      simpa only [Nat.cast_prod,f] using Nat.cast_le (α := ℝ) |>.mpr h
    _ = ∏ c, 𝔼 x, f c x := NativeLogGap.product_mean f
    _ = ∏ c ∈ J, 𝔼 x, f c x := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) ?_
      intro c _ h
      simp [f,choices,h]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ Nat.cast_nonneg _) ?_
      intro c h
      simpa only [f,choices,Finset.mem_univ,ite_true,ite_eq_left h] using mean k g c

end

/-! ## Splitting the available bits between upper words and any additional summary -/

section

variable (k : ℕ)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Columns" => Finset (Fin (count k))

local notation "Widths" => Fin (count k) → ℕ

theorem price (J : Columns) (g : Widths) {r : ℕ}
    (h : 2 * (∑ c ∈ J, (1/2:ℝ)^g c) ≤ r) :
    volume k T (read k J g) ≤ 2^r := by
  refine (product k T J g).trans ?_
  calc
    _ ≤ ∏ c ∈ J, Real.exp ((1/2:ℝ)^g c) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun c _ ↦ ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ Real.exp (r * Real.log 2) := by
      rw [← Real.exp_sum,Real.exp_le_exp]
      have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
      rw [Real.log_inv] at ht
      have hh : (1/2:ℝ) ≤ Real.log 2 := by norm_num at ht; linarith
      exact le_trans (show _ ≤ r * (1/2:ℝ) by linarith)
        (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
    _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by positivity)]

def Fits (J : Columns) (g : Widths) (b : ℕ) :=
  ∃ r : ℕ, reserve k + r + b ≤ T.card ∧ 2 * (∑ c ∈ J, (1/2:ℝ)^g c) ≤ r

theorem constant_width (J : Columns) {g r b : ℕ}
    (hr : reserve k + r + b ≤ T.card) (h : 2 * J.card ≤ r * 2^g) :
    Fits k T J (fun _ ↦ g) b := by
  refine ⟨r,hr,?_⟩
  rw [Finset.sum_const,nsmul_eq_mul,div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ (by positivity),mul_one]
  exact_mod_cast h

def Reads (J : Columns) (g : Widths) (b : ℕ) (f : ViewObserver k) :=
  ∃ K : Body → Bits b, NativeHints.Reads k T (fun y ↦ (read k J g y,K y)) f

theorem family (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop, ∃ U J g b,
      Fits i U J g b ∧ Reads i U J g b (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply NativeMenu.patterns_secure hl P 1 f hf
  filter_upwards [ha] with i hi
  obtain ⟨U,J,g,b,⟨r,hr,h⟩,K,hK⟩ := hi
  refine ⟨U,_,_,by omega,hK,?_⟩
  rw [Polynomial.eval_one,Nat.cast_one,one_mul]
  refine (NativeMenu.extra i U (read i J g) K).trans ?_
  refine (mul_le_mul_of_nonneg_right (price i U J g h) (Nat.cast_nonneg _)).trans ?_
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBand
