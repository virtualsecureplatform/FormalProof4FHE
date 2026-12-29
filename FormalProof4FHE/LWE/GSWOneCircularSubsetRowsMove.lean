import FormalProof4FHE.LWE.GSWOneCircularRowCenterSecurity

/-! # A joint change of a subset of mask rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SubsetRows
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open FirstMask (draw)
open SampleMix (fixed)

/-! ## Short low digits complete any small nonzero scalar to a uniform word -/

section

variable {w h : ℕ}
local notation "W" => ZMod (modulus w)

def low (h : ℕ) (u : W) : W := ↑(u.val % 2^h)

theorem size (h : ℕ) (u : W) :
    (LatticeCrypto.centeredRepr (low h u)).natAbs ≤ 2^h :=
  (centeredRepr_natCast_natAbs_le (q := modulus w) _).trans (Nat.mod_lt _ (by positivity)).le

theorem factor {m : ℕ} (hm : 0 < m) (hl : m < 2^(h+1)) :
    (m : W) ∣ ↑(2^h : ℕ) := by
  let q := modulus w
  have hd : (m.gcd q) ∣ 2^h := by
    have hx : m.gcd q ∣ 2^width w := by
      rw [← show q = 2^width w by unfold q modulus width; rfl]
      exact Nat.gcd_dvd_right m q
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
    have ht := Nat.le_of_dvd hm (Nat.gcd_dvd_left m q)
    rw [hj] at ht ⊢
    have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (ht.trans_lt hl)
    exact pow_dvd_pow 2 (by omega)
  have hp : (m : W) ∣ ↑(m.gcd q) := by
    refine ⟨↑(m.gcdA q),?_⟩
    have hx := congrArg (fun a : ℤ ↦ (a : W)) (Nat.gcd_eq_gcd_ab m q)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at hx
    rw [hx,show (q : W) = 0 from ZMod.natCast_self _,zero_mul,add_zero]
  exact hp.trans (Nat.cast_dvd_cast hd)

theorem difference {p m : ℕ} (hp : p < 2^(h+1)) (hm : m < 2^(h+1)) (hpm : p ≠ m) :
    ((p : W) - m) ∣ ↑(2^h : ℕ) := by
  rcases lt_or_gt_of_ne hpm with ht|ht
  · rw [← neg_dvd,neg_sub,← Nat.cast_sub ht.le]
    exact factor (by omega) (by omega)
  · rw [← Nat.cast_sub ht.le]
    exact factor (by omega) (by omega)

theorem digits (a : W) (ha : a ∣ ↑(2^h : ℕ)) (u : W) : a ∣ u - low h u := by
  refine ha.trans ⟨↑(u.val / 2^h),?_⟩
  rw [sub_eq_iff_eq_add',low,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,
    ZMod.natCast_zmod_val]

end

section

variable {w h n : ℕ}
local notation "W" => ZMod (modulus w)
local notation "V" => Fin n → ZMod (modulus w)

theorem shift (a : W) (ha : a ∣ ↑(2^h : ℕ)) (u : V) (f : V → ℝ) :
    (𝔼 r : V, f (a • r + low h ∘ u)) = 𝔼 r : V, f (a • r + u) := by
  choose t ht using fun j ↦ digits a ha (u j)
  have he : u - low h ∘ u = a • t := funext ht
  refine Fintype.expect_equiv (Equiv.subRight t) _ _ fun r ↦ ?_
  change f _ = f (a • (r - t) + u)
  rw [smul_sub,← he]
  congr 1
  abel

theorem uniform (a : W) (ha : a ∣ ↑(2^h : ℕ)) (f : V → ℝ) :
    (𝔼 u : V, 𝔼 r : V, f (a • r + low h ∘ u)) = 𝔼 u : V, f u := by
  simp_rw [shift a ha]
  rw [Finset.expect_comm]
  have ht (r : V) : (𝔼 u : V, f (a • r + u)) = 𝔼 u : V, f u :=
    Fintype.expect_equiv (Equiv.addLeft (a • r)) _ _ fun _ ↦ rfl
  simp_rw [ht]
  exact Finset.expect_const Finset.univ_nonempty _

end

/-! ## Changing any selection of mask rows by a common increment -/

section

variable {k d : ℕ}
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "As" => Restriction.Masks (modulus k) d (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "w" => width k
local notation "S" => batch (modulus k) d (Nat.choose d 2) (width k)
local notation "Z" => ZMod (modulus k)

def overlap (s x : Ks) : ℕ := ∑ i, if s i && x i then 1 else 0

theorem overlap_le (s x : Ks) : overlap s x ≤ d := by
  simpa only [overlap,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
    (Finset.sum_le_sum (s := Finset.univ) (f := fun i ↦ if s i && x i then 1 else 0)
      (g := fun _ ↦ (1:ℕ)) fun i _ ↦ by split <;> simp)

def outer (x : Ks) (r : Ys) : As :=
  Matrix.of fun i j ↦ if x i then r j else 0

theorem row (s x : Ks) (r : Ys) :
    binaryEmbed s ᵥ* outer x r = (overlap s x : Z) • r := by
  funext j
  simp only [vecMul,dotProduct,outer,Matrix.of_apply,overlap,Pi.smul_apply,smul_eq_mul,
    Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> cases hx : x i <;> simp [binaryEmbed,hs]

def offset (h p : ℕ) (x : Ks) (u r : Ys) : Tr :=
  (outer x r, (p : Z) • r + low h ∘ u)

theorem entry (h p : ℕ) (s x : Ks) (e : Ys) (A : As) (u r : Ys) :
    draw s e A + offset h p x u r =
      draw s (e + (((p : Z) - overlap s x) • r + low h ∘ u)) (A + outer x r) := by
  refine Prod.ext rfl ?_
  simp only [draw,offset,Prod.snd_add,vecMul_add,row,sub_smul]
  abel

def move (h p : ℕ) (x : Ks) (D : Test) : Test :=
  OrderRank.chooseTest ($ᵗ Ys) fun u ↦
    OrderRank.chooseTest ($ᵗ Ys) fun r ↦ D ∘ (· + offset h p x u r)

theorem average (h p : ℕ) (x : Ks) (D : Test) (X : Tr) :
    yes (move h p x D X) = 𝔼 u : Ys, 𝔼 r : Ys, yes (D (X + offset h p x u r)) := by
  simp only [move,OrderRank.chooseTest,yes,Function.comp_apply,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem cheap (h p : ℕ) (x : Ks) {D : Test} {a : ℕ} (hd : Mixture S D a) :
    Mixture S (move h p x D) (FirstMask.price d n w + a) := by
  apply OrderRank.choose_size
  intro u
  apply OrderRank.choose_size
  intro r
  exact NativeCoupled.compose _
    (bundle (HintBatches.translate input (offset h p x u r))) hd

end

/-! ## A table law selected by the integer overlap -/

section

variable {k d : ℕ}
local notation "Ks" => Bits d
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "Z" => ZMod (modulus k)

noncomputable def integrate (h p : ℕ) (x : Ks) (f : Tr → ℝ) (X : Tr) :=
  𝔼 u : Ys, 𝔼 r : Ys, f (X + offset h p x u r)

theorem switch (h p : ℕ) (s x : Ks) (e : Ys) (f : Tr → ℝ) :
    expectation (fixed s e) (integrate h p x f) =
      𝔼 u : Ys, 𝔼 r : Ys,
        expectation (fixed s (e + (((p : Z) - overlap s x) • r + low h ∘ u))) f := by
  simp only [integrate,fixed,map_eq_bind_pure_comp,Span.bind_E,Function.comp_apply,
    expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (outer x r)) _ _ fun A ↦ ?_
  rw [entry]
  rfl

theorem match_law (h : ℕ) (s x : Ks) (e : Ys) (f : Tr → ℝ) :
    expectation (fixed s e) (integrate h (overlap s x) x f) =
      𝔼 u : Ys, expectation (fixed s (e + low h ∘ u)) f := by
  simp only [switch,sub_self,zero_smul,zero_add,Finset.expect_const Finset.univ_nonempty]

theorem fresh (s : Ks) (e : Ys) (f : Tr → ℝ) :
    (𝔼 u : Ys, expectation (fixed s (e + u)) f) = expectation ($ᵗ Tr) f := by
  simp only [fixed,map_eq_bind_pure_comp,Span.bind_E,Function.comp_apply,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm,← Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  let E := (Equiv.addLeft e).trans (Equiv.addLeft (binaryEmbed s ᵥ* A))
  exact Fintype.expect_equiv E _ _ fun _ ↦ rfl

theorem miss_law {h p : ℕ} (s x : Ks) (e : Ys) (f : Tr → ℝ)
    (hh : d < 2^(h+1)) (hp : p ≤ d) (hn : p ≠ overlap s x) :
    expectation (fixed s e) (integrate h p x f) = expectation ($ᵗ Tr) f := by
  rw [switch,← fresh s e]
  exact SubsetRows.uniform ((p : Z) - (overlap s x : Z))
    (difference (hp.trans_lt hh) ((overlap_le s x).trans_lt hh) hn)
    (fun u : Ys ↦ expectation (fixed s (e + u)) f)

theorem bound (h p : ℕ) (x : Ks) (D : Test) (c : ℝ) (X : Tr) :
    |yes (move h p x D X) - c| ≤ integrate h p x (fun Y ↦ |yes (D Y) - c|) X := by
  rw [average,integrate]
  let g (u r : Ys) := yes (D (X + offset h p x u r))
  have ha (f : Ys → ℝ) : |(𝔼 r, f r) - c| ≤ 𝔼 r, |f r - c| := by
    refine le_trans ?_ (Finset.abs_expect_le _ (fun r ↦ f r - c))
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  exact (ha (fun u ↦ 𝔼 r, g u r)).trans (Finset.expect_le_expect fun u _ ↦ ha (g u))

end

end FormalProof4FHE.LWE.GSWOneCircular.SubsetRows
