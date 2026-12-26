module
public import FormalProof4FHE.TFHE.PBSFringeWideACReal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 40000

/-!
# `Fine4` (`≤ 1/2^3311`), `Fine6` (`≤ 1/2^3504`), and Cauchy-Schwarz `Fine5` (`≤ 1/2^3407`)

Uses time-domain pointwise nonnegativity (`0 ≤ μExact ≤ μUpper`) with:
- 2-digit deduplication (`same2`, `T2TwoInt`, `STwoInt`, `v4Step5`) for `Sym^4`,
- 1-digit deduplication (`same1`, `T2Int`, `SOneInt`, `v6Step6`) for `Sym^6`,
- Cauchy-Schwarz on `conv5_le_sqrt_conv4_conv6` for `k = 5` (any shift `L`, covering both
  `r = 5` no-loop and `r = 5 + loop`).
-/

def qDiff (Δ : Word) : Fin 16384 := ⟨Δ.val / 262144, by have := Δ.isLt; omega⟩
def rDiff (Δ : Word) : Fin 262144 := ⟨Δ.val % 262144, Nat.mod_lt _ (by decide)⟩

private theorem fin16384_val_one : (1 : Fin 16384).val = 1 := rfl

private theorem fin_add2_val {N : ℕ} (a b : Fin N) :
    (a + b).val = (a.val + b.val) % N := Fin.val_add a b

private theorem fin_add3_val {N : ℕ} (a b c : Fin N) :
    (a + b + c).val = (a.val + b.val + c.val) % N := by
  simp only [Fin.val_add, Nat.mod_add_mod]

private theorem fin_add4_val {N : ℕ} (a b c d : Fin N) :
    (a + b + c + d).val = (a.val + b.val + c.val + d.val) % N := by
  simp only [Fin.val_add, Nat.mod_add_mod]

private theorem fin_sub_val_poly {N : ℕ} (a b : Fin N) :
    (a - b).val = (N - b.val + a.val) % N := Fin.val_sub a b

private theorem expect_add_group {G : Type*} [Fintype G] [AddGroup G] (a : G) (f : G → ℝ) :
    (𝔼 q : G, f (q + a)) = 𝔼 q : G, f q :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

private theorem expect_sub_group {G : Type*} [Fintype G] [AddGroup G] (a : G) (f : G → ℝ) :
    (𝔼 q : G, f (q - a)) = 𝔼 q : G, f q :=
  Fintype.expect_equiv (Equiv.subRight a) _ _ (fun _ => rfl)

private theorem sum_fin_eq_sum_range {N : ℕ} (g : ℕ → ℝ) :
    (∑ r : Fin N, g r.val) = ∑ r ∈ Finset.range N, g r :=
  Fin.sum_univ_eq_sum_range g N

private theorem word_val_intCast (z : ℤ) :
    ((z : Word).val : ℤ) = z % (2 ^ 32 : ℤ) := by
  have h := Fin.val_intCast (n := 2 ^ 32) z
  rw [show (z : Word).val = (z % (2 ^ 32 : ℤ)).toNat by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h]
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))

private theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (Real.sqrt x) ^ n = Real.sqrt (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx n)]

theorem qWord_add_small_eq (x : ℤ) {δ : ℕ} (hδ : δ < 262144) :
    qWord (x + δ) = qWord x + (if 262144 - (rWord x).val ≤ δ then 1 else 0) := by
  have hdx := word_decomp x
  have hmod : (x + δ + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      (262144 * ((qWord x).val : ℤ) + ((rWord x).val : ℤ) + (δ : ℤ)) % (2 ^ 32 : ℤ) := by
    have h1 : x + δ + 262144 * 10922 + 131072 = (x + 262144 * 10922 + 131072) + δ := by ring
    rw [h1, Int.add_emod, hdx, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ δ) (by omega : (δ : ℤ) < 2 ^ 32)]
  set q := (qWord x).val
  set r := (rWord x).val
  have hq : q < 16384 := (qWord x).isLt
  have hr : r < 262144 := (rWord x).isLt
  by_cases hlt : 262144 - r ≤ δ
  · simp only [hlt, ↓reduceIte]
    apply Fin.ext; unfold qWord; simp only [Fin.val_add, fin16384_val_one]; rw [hmod]
    by_cases hqtop : q + 1 < 16384
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · have : (262144 * (q : ℤ) + r + δ) % (2 ^ 32 : ℤ) = (r + δ - 262144 : ℤ) := by
        have h2 : 262144 * (q : ℤ) + r + δ = (r + δ - 262144 : ℤ) + 2 ^ 32 := by omega
        rw [h2, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [this]; omega
  · simp only [hlt, ↓reduceIte, add_zero]
    apply Fin.ext; unfold qWord; dsimp only; rw [hmod]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem qr_of_linear {x : ℤ} {Q R : ℕ}
    (hsum : (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) = (262144 * (Q : ℤ) + (R : ℤ)) % (2 ^ 32 : ℤ)) :
    (qWord x).val = (Q + R / 262144) % 16384 ∧ (rWord x).val = R % 262144 := by
  set Q' := Q + R / 262144
  set R' := R % 262144
  have hQR : 262144 * (Q : ℤ) + (R : ℤ) = 262144 * (Q' : ℤ) + (R' : ℤ) := by
    have : 262144 * (R / 262144) + R % 262144 = R := Nat.div_add_mod R 262144
    omega
  have hR' : R' < 262144 := Nat.mod_lt R (by decide)
  have hmod : (262144 * (Q' : ℤ) + (R' : ℤ)) % (2 ^ 32 : ℤ) =
      262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ) := by
    have hdiv : Q' = 16384 * (Q' / 16384) + Q' % 16384 := (Nat.div_add_mod Q' 16384).symm
    have heq : 262144 * (Q' : ℤ) + (R' : ℤ) =
        (262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ)) + ((Q' / 16384 : ℕ) : ℤ) * (2 ^ 32 : ℤ) := by
      have : (Q' : ℤ) = 16384 * ((Q' / 16384 : ℕ) : ℤ) + ((Q' % 16384 : ℕ) : ℤ) := by exact_mod_cast hdiv
      rw [this]; ring
    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by
      have := Nat.mod_lt Q' (by decide : 0 < 16384); omega)]
  have htot : (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ) := hsum.trans (by rw [hQR, hmod])
  constructor
  · unfold qWord; dsimp only; rw [htot]
    have hdiv : (262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ)) / 262144 = ((Q' % 16384 : ℕ) : ℤ) := by
      rw [Int.mul_add_ediv_left _ _ (by decide), Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    rw [hdiv]; exact Int.toNat_natCast _
  · unfold rWord; dsimp only; rw [htot]
    have hrem : (262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ)) % 262144 = (R' : ℤ) := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hrem]; exact Int.toNat_natCast _

theorem word_sub_val_int (a b : Word) :
    ((a - b : Word).val : ℤ) = (((a.val : ℤ) - (b.val : ℤ)) % (2 ^ 32 : ℤ)) := by
  have ha := a.isLt; have hb := b.isLt
  have hsub : (a - b : Word).val = (a.val + (2 ^ 32 - b.val)) % 2 ^ 32 := by
    rw [Fin.val_sub, add_comm]
  rw [hsub]
  by_cases hle : b.val ≤ a.val
  · have hnat : (a.val + (2 ^ 32 - b.val)) % 2 ^ 32 = a.val - b.val := by
      have : a.val + (2 ^ 32 - b.val) = (a.val - b.val) + 2 ^ 32 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hnat, Nat.cast_sub hle, Int.emod_eq_of_lt (by omega) (by omega)]
  · have hnat : (a.val + (2 ^ 32 - b.val)) % 2 ^ 32 = 2 ^ 32 + a.val - b.val := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hnat, Nat.cast_sub (by omega : b.val ≤ 2 ^ 32 + a.val)]
    have heq : (a.val : ℤ) - (b.val : ℤ) = ((2 ^ 32 : ℤ) + (a.val : ℤ) - (b.val : ℤ)) + (-1) * (2 ^ 32 : ℤ) := by ring
    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    push_cast; ring

theorem word_sub_mod_qr (a b : Word) :
    ((a.val : ℤ) - (b.val : ℤ)) ≡
      262144 * (((a - b : Word).val / 262144 : ℕ) : ℤ) + (((a - b : Word).val % 262144 : ℕ) : ℤ) [ZMOD 2 ^ 32] := by
  unfold Int.ModEq
  rw [← word_sub_val_int a b]
  have hdm : 262144 * ((a - b : Word).val / 262144) + (a - b : Word).val % 262144 = (a - b : Word).val :=
    Nat.div_add_mod _ 262144
  have hcast : 262144 * (((a - b : Word).val / 262144 : ℕ) : ℤ) + (((a - b : Word).val % 262144 : ℕ) : ℤ) =
      ((a - b : Word).val : ℤ) := by exact_mod_cast hdm
  rw [hcast, Int.emod_eq_of_lt (by omega) (by have := (a - b : Word).isLt; omega)]

/-! ## Section 1: Generic `k`-fold lifted collision area `areaK` and `μExact` -/

def rectK (k : ℕ) (x z : Space) (L : Marks) (a : Fin k → Space) : Prop :=
  (∑ j : Fin k, DoubleView.diff x z (a j)) = L

def liftedK (k : ℕ) (P : (Fin k → Space) → Prop) (u : Fin k → Space) : Prop :=
  ∃ (a : Fin k → Space) (e : Fin k → Offset), P a ∧ ∀ j : Fin k, a j + widen (e j) = u j

def areaK (k : ℕ) (x z : Space) (L : Marks) : ℝ :=
  𝔼 u : Fin k → Space, flag (liftedK k (rectK k x z L) u)

def reach1 (qD : Fin 16384) (rD : Fin 262144) (q : Fin 16384) (r : Fin 262144)
    (z0 : Fin 7 × Bool → ZMod 2) : Prop :=
  ∃ e : Fin 22272,
    let qz : Fin 16384 := q + (if 262144 ≤ r.val + e.val then 1 else 0)
    let c : ℕ := (r.val + rD.val + e.val) / 262144 - (r.val + e.val) / 262144
    z0 = fun p => wordTag qz p.1 p.2 + wordTag (qz + qD + ⟨c, by
      have := r.isLt; have := rD.isLt; have := e.isLt; omega⟩) p.1 p.2

def μExact (qD : Fin 16384) (rD : Fin 262144) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
  𝔼 qr : Fin 16384 × Fin 262144, flag (reach1 qD rD qr.1 qr.2 z0)

theorem μExact_nonneg (qD : Fin 16384) (rD : Fin 262144) (z0 : Fin 7 × Bool → ZMod 2) :
    0 ≤ μExact qD rD z0 :=
  Finset.expect_nonneg fun _ _ => flag_nonneg _

theorem diff_mem_reach1 (x z a u : Space) (e : Offset) (h : a + widen e = u) (i : Suffix) :
    reach1 (qDiff (z i - x i)) (rDiff (z i - x i))
      (qrEquiv ((z i).val : ℤ) (u i)).1 (qrEquiv ((z i).val : ℤ) (u i)).2
      (flatMarks (DoubleView.diff x z a) i) := by
  have hu : a i + ⟨(e i).val, by have := (e i).isLt; omega⟩ = u i := by
    have := congrFun h i
    simpa only [Pi.add_apply, widen] using this
  have hsub_a : ∀ w : Space, Rectangle.pair w a i ≡
      -((u i).val : ℤ) - ((w i).val : ℤ) + ((e i).val : ℤ) [ZMOD 2 ^ 32] := fun w => by
    have hp := pair_sub_widen a w e i
    rw [h] at hp
    have hcomm : Rectangle.pair a w i = Rectangle.pair w a i := by
      unfold Rectangle.pair; ring
    have hcomm2 : Rectangle.pair u w i = -((u i).val : ℤ) - ((w i).val : ℤ) := by
      unfold Rectangle.pair; ring
    rw [hcomm, hcomm2] at hp
    exact hp
  have h1 := hsub_a z
  have h2 := hsub_a x
  set q := (qrEquiv ((z i).val : ℤ) (u i)).1
  set r := (qrEquiv ((z i).val : ℤ) (u i)).2
  set qD := qDiff (z i - x i)
  set rD := rDiff (z i - x i)
  have hq_eq : qWord (-((u i).val : ℤ) - ((z i).val : ℤ)) = q := rfl
  have hr_eq : rWord (-((u i).val : ℤ) - ((z i).val : ℤ)) = r := rfl
  have hdz := word_decomp (-((u i).val : ℤ) - ((z i).val : ℤ))
  have hdiff_mod : ((z i).val : ℤ) - ((x i).val : ℤ) ≡
      262144 * (qD.val : ℤ) + (rD.val : ℤ) [ZMOD 2 ^ 32] :=
    word_sub_mod_qr (z i) (x i)
  have hqz : qWord (Rectangle.pair z a i) = q + (if 262144 ≤ r.val + (e i).val then 1 else 0) := by
    rw [qWord_congr h1, qWord_add_small_eq _ (by have := (e i).isLt; omega), hq_eq, hr_eq]
    have hrlt := r.isLt; have helt := (e i).isLt
    by_cases hle : 262144 ≤ r.val + (e i).val
    · have hle' : 262144 - r.val ≤ (e i).val := by omega
      simp only [hle, hle', ↓reduceIte]
    · have hle' : ¬(262144 - r.val ≤ (e i).val) := by omega
      simp only [hle, hle', ↓reduceIte]
  have hqx : qWord (Rectangle.pair x a i) =
      q + (if 262144 ≤ r.val + (e i).val then 1 else 0) + qD +
        ⟨(r.val + rD.val + (e i).val) / 262144 - (r.val + (e i).val) / 262144,
          by have := r.isLt; have := rD.isLt; have := (e i).isLt; omega⟩ := by
    rw [qWord_congr h2]
    have hsum : (-((u i).val : ℤ) - ((x i).val : ℤ) + ((e i).val : ℤ) + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
        (262144 * ((q.val : ℤ) + (qD.val : ℤ)) + ((r.val : ℤ) + (rD.val : ℤ) + ((e i).val : ℤ))) % (2 ^ 32 : ℤ) := by
      have ha1 : -((u i).val : ℤ) - ((x i).val : ℤ) + ((e i).val : ℤ) + 262144 * 10922 + 131072 =
          (-((u i).val : ℤ) - ((z i).val : ℤ) + 262144 * 10922 + 131072) +
          (((z i).val : ℤ) - ((x i).val : ℤ)) + ((e i).val : ℤ) := by ring
      unfold Int.ModEq at hdiff_mod
      rw [ha1, Int.add_emod, Int.add_emod (_ + _ + _), hdz, hdiff_mod, hq_eq, hr_eq]
      simp only [Int.add_emod_emod, Int.emod_add_emod]
      congr 1; ring
    have hqr := qr_of_linear (Q := q.val + qD.val) (R := r.val + rD.val + (e i).val)
      (by simpa only [Nat.cast_add] using hsum)
    have hrlt := r.isLt; have hrdlt := rD.isLt; have helt := (e i).isLt
    apply Fin.ext
    rw [hqr.1]
    by_cases hle : 262144 ≤ r.val + (e i).val
    · have hdiv : (r.val + (e i).val) / 262144 = 1 := by omega
      have hdiv2 : 1 ≤ (r.val + rD.val + (e i).val) / 262144 := by omega
      have hite : (if 262144 ≤ r.val + (e i).val then (1 : Fin 16384) else 0) = 1 := by simp [hle]
      rw [hite, fin_add4_val]
      simp only [hdiv, Fin.val_one]
      have hsub1 : 1 + ((r.val + rD.val + (e i).val) / 262144 - 1) = (r.val + rD.val + (e i).val) / 262144 := by
        rw [Nat.add_comm, Nat.sub_add_cancel hdiv2]
      exact congrArg (· % 16384) (by linarith)
    · have hdiv : (r.val + (e i).val) / 262144 = 0 := by omega
      have hite : (if 262144 ≤ r.val + (e i).val then (1 : Fin 16384) else 0) = 0 := by simp [hle]
      rw [hite, add_zero, fin_add3_val]
      simp only [hdiv, Nat.sub_zero]
  refine ⟨e i, ?_⟩
  funext p
  change Rectangle.tag (Rectangle.pair x a i) p.1 p.2 - Rectangle.tag (Rectangle.pair z a i) p.1 p.2 = _
  rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm, tag_eq_wordTag, tag_eq_wordTag, hqz, hqx]

theorem areaK_le_convK (k : ℕ) (x z : Space) (L : Marks) :
    areaK k x z L ≤
      ∏ i : Suffix,
        ∑ zv : Fin k → (Fin 7 × Bool → ZMod 2),
          flag ((∑ j : Fin k, zv j) = flatMarks L i) *
            ∏ j : Fin k, μExact (qDiff (z i - x i)) (rDiff (z i - x i)) (zv j) := by
  let g (i : Suffix) (ui : Fin k → Word) : ℝ :=
    ∑ zv : Fin k → (Fin 7 × Bool → ZMod 2),
      flag ((∑ j : Fin k, zv j) = flatMarks L i) *
        ∏ j : Fin k, flag (reach1 (qDiff (z i - x i)) (rDiff (z i - x i))
          (qrEquiv ((z i).val : ℤ) (ui j)).1 (qrEquiv ((z i).val : ℤ) (ui j)).2 (zv j))
  have hpt : ∀ u : Fin k → Space,
      flag (liftedK k (rectK k x z L) u) ≤ ∏ i : Suffix, g i (fun j => u j i) := by
    intro u
    by_cases hl : liftedK k (rectK k x z L) u
    · rw [flag_true hl]
      obtain ⟨a, e, hrect, hae⟩ := hl
      have h1 : ∀ i : Suffix, (1 : ℝ) ≤ g i (fun j => u j i) := fun i => by
        let zv0 : Fin k → (Fin 7 × Bool → ZMod 2) := fun j => flatMarks (DoubleView.diff x z (a j)) i
        have hsum0 : (∑ j : Fin k, zv0 j) = flatMarks L i := by
          funext p
          have hp := congrFun (congrFun (congrFun hrect i) p.1) p.2
          simp only [Finset.sum_apply] at hp ⊢
          exact hp
        have hreach0 : ∀ j : Fin k,
            reach1 (qDiff (z i - x i)) (rDiff (z i - x i))
              (qrEquiv ((z i).val : ℤ) (u j i)).1 (qrEquiv ((z i).val : ℤ) (u j i)).2 (zv0 j) :=
          fun j => diff_mem_reach1 x z (a j) (u j) (e j) (hae j) i
        have hterm : (1 : ℝ) = flag ((∑ j : Fin k, zv0 j) = flatMarks L i) *
            ∏ j : Fin k, flag (reach1 (qDiff (z i - x i)) (rDiff (z i - x i))
              (qrEquiv ((z i).val : ℤ) (u j i)).1 (qrEquiv ((z i).val : ℤ) (u j i)).2 (zv0 j)) := by
          rw [flag_true hsum0, one_mul]
          symm
          exact Finset.prod_eq_one fun j _ => flag_true (hreach0 j)
        rw [hterm]
        exact Finset.single_le_sum (f := fun zv => flag ((∑ j : Fin k, zv j) = flatMarks L i) *
          ∏ j : Fin k, flag (reach1 (qDiff (z i - x i)) (rDiff (z i - x i))
            (qrEquiv ((z i).val : ℤ) (u j i)).1 (qrEquiv ((z i).val : ℤ) (u j i)).2 (zv j)))
          (fun _ _ => mul_nonneg (flag_nonneg _) (Finset.prod_nonneg fun _ _ => flag_nonneg _))
          (Finset.mem_univ zv0)
      have h1prod : ∀ (s : Finset Suffix) (f : Suffix → ℝ), (∀ i ∈ s, 1 ≤ f i) → 1 ≤ ∏ i ∈ s, f i := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.prod_insert hat]
          exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self ..))
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact h1prod Finset.univ _ fun i _ => h1 i
    · rw [flag_false hl]
      exact Finset.prod_nonneg fun i _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (Finset.prod_nonneg fun _ _ => flag_nonneg _)
  let flipEquiv : (Fin k → Space) ≃ (Suffix → (Fin k → Word)) := Equiv.piComm (fun _ _ => Word)
  have h1 : areaK k x z L ≤ 𝔼 u : Fin k → Space, ∏ i : Suffix, g i (fun j => u j i) :=
    Finset.expect_le_expect fun u _ => hpt u
  refine h1.trans_eq ?_
  rw [Fintype.expect_equiv flipEquiv
    (fun u : Fin k → Space => ∏ i : Suffix, g i (fun j => u j i))
    (fun v : Suffix → (Fin k → Word) => ∏ i : Suffix, g i (v i)) (fun _ => rfl)]
  rw [expect_prod_pi g]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold g
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun zv _ => ?_
  rw [← Finset.mul_expect]
  congr 1
  rw [expect_prod_pi (fun (j : Fin k) (w : Word) =>
    flag (reach1 (qDiff (z i - x i)) (rDiff (z i - x i))
      (qrEquiv ((z i).val : ℤ) w).1 (qrEquiv ((z i).val : ℤ) w).2 (zv j)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact Fintype.expect_equiv (qrEquiv ((z i).val : ℤ)) _ _ (fun _ => rfl)

/-! ## Section 2: Time-domain deduplication upper bounds (`μUpper1`, `μUpper2`) -/

def same1 (qD : Fin 16384) (c : Fin 2) (q : Fin 16384) : Prop :=
  q.val % 4 < 3 ∧
  (q.val % 4 + qD.val % 4 + c.val) / 4 = (q.val % 4 + 1 + qD.val % 4 + c.val) / 4 ∧
  (digTagNat (q.val % 4) ^^^ digTagNat ((q.val % 4 + qD.val % 4 + c.val) % 4)) =
    (digTagNat (q.val % 4 + 1) ^^^ digTagNat ((q.val % 4 + 1 + qD.val % 4 + c.val) % 4))

def same2 (qD : Fin 16384) (c : Fin 2) (q : Fin 16384) : Prop :=
  q.val % 16 < 15 ∧
  (q.val % 16 + qD.val % 16 + c.val) / 16 = (q.val % 16 + 1 + qD.val % 16 + c.val) / 16 ∧
  (tag2Nat (q.val % 16) ^^^ tag2Nat ((q.val % 16 + qD.val % 16 + c.val) % 16)) =
    (tag2Nat (q.val % 16 + 1) ^^^ tag2Nat ((q.val % 16 + 1 + qD.val % 16 + c.val) % 16))

private theorem digTag_eq_of_nat_xor {a1 b1 a2 b2 : ℕ}
    (h : (digTagNat a1 ^^^ digTagNat b1) = (digTagNat a2 ^^^ digTagNat b2)) (bt : Bool) :
    digTag ⟨a1 % 4, Nat.mod_lt _ (by decide)⟩ bt + digTag ⟨b1 % 4, Nat.mod_lt _ (by decide)⟩ bt =
    digTag ⟨a2 % 4, Nat.mod_lt _ (by decide)⟩ bt + digTag ⟨b2 % 4, Nat.mod_lt _ (by decide)⟩ bt := by
  have h1 : ∀ n : ℕ, digTagNat n = digTagNat (n % 4) := fun n => by
    unfold digTagNat; rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.mod_mod]
  rw [h1 a1, h1 b1, h1 a2, h1 b2] at h
  have hall : ∀ (x1 y1 x2 y2 : Fin 4) (b : Bool),
      (digTagNat x1.val ^^^ digTagNat y1.val) = (digTagNat x2.val ^^^ digTagNat y2.val) →
      digTag x1 b + digTag y1 b = digTag x2 b + digTag y2 b := by decide
  exact hall ⟨a1 % 4, Nat.mod_lt _ (by decide)⟩ ⟨b1 % 4, Nat.mod_lt _ (by decide)⟩
    ⟨a2 % 4, Nat.mod_lt _ (by decide)⟩ ⟨b2 % 4, Nat.mod_lt _ (by decide)⟩ bt h

theorem same1_imp_tag_eq (qD : Fin 16384) (c : Fin 2) (q : Fin 16384) (h : same1 qD c q) :
    (fun p : Fin 7 × Bool => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2) =
    (fun p : Fin 7 × Bool => wordTag (q + 1) p.1 p.2 + wordTag (q + 1 + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2) := by
  rcases h with ⟨hq3, hcar, hxor⟩
  have hq_lt := q.isLt; have hqd_lt := qD.isLt; have hc_lt := c.isLt
  funext ⟨r, bt⟩
  have hq1_val : (q + 1).val = q.val + 1 := by
    simp only [Fin.val_add, Fin.val_one]; omega
  have hsum1 : (q + qD + ⟨c.val, by omega⟩).val = (q.val + qD.val + c.val) % 16384 := by
    simp only [Fin.val_add, Nat.mod_add_mod]
  have hsum2 : (q + 1 + qD + ⟨c.val, by omega⟩).val = (q.val + 1 + qD.val + c.val) % 16384 := by
    rw [fin_add4_val]; rfl
  unfold wordTag
  by_cases hr0 : r.val = 0
  · simp only [hr0, pow_zero, Nat.div_one, hq1_val, hsum1, hsum2,
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16384)]
    have hm1 : (q.val + qD.val + c.val) % 4 = (q.val % 4 + qD.val % 4 + c.val) % 4 := by omega
    have hm2 : (q.val + 1 + qD.val + c.val) % 4 = (q.val % 4 + 1 + qD.val % 4 + c.val) % 4 := by omega
    have hm3 : (q.val + 1) % 4 = (q.val % 4 + 1) % 4 := by omega
    have hdx := digTag_eq_of_nat_xor hxor bt
    have h4 : (q.val % 4 + 1) % 4 = q.val % 4 + 1 := by omega
    simp only [Nat.mod_mod] at hdx
    simpa only [hm1, hm2, hm3, h4] using hdx
  · have hr1 : 1 ≤ r.val := by omega
    have hdvd : 4 ∣ 4 ^ r.val := dvd_pow_self 4 (by omega)
    have hpow_eq : 4 ^ r.val = 4 * 4 ^ (r.val - 1) := by
      conv_lhs => rw [show r.val = (r.val - 1) + 1 by omega, pow_succ']
    have hq_div : (q + 1).val / 4 ^ r.val = q.val / 4 ^ r.val := by
      rw [hq1_val, hpow_eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    have hs_div : (q + 1 + qD + ⟨c.val, by omega⟩).val / 4 ^ r.val =
        (q + qD + ⟨c.val, by omega⟩).val / 4 ^ r.val := by
      rw [hsum1, hsum2, hpow_eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1
      have hdiv4 : (q.val + 1 + qD.val + c.val) / 4 = (q.val + qD.val + c.val) / 4 := by omega
      have h16384 : ∀ m : ℕ, (m % 16384) / 4 = (m / 4) % 4096 := fun m => by omega
      rw [h16384, h16384, hdiv4]
    congr 1
    · congr 1; exact Fin.ext (by dsimp only; rw [hq_div])
    · congr 1; exact Fin.ext (by dsimp only; rw [hs_div])

theorem same2_imp_tag_eq (qD : Fin 16384) (c : Fin 2) (q : Fin 16384) (h : same2 qD c q) :
    (fun p : Fin 7 × Bool => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2) =
    (fun p : Fin 7 × Bool => wordTag (q + 1) p.1 p.2 + wordTag (q + 1 + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2) := by
  rcases h with ⟨hq15, hcar, hxor⟩
  have hq_lt := q.isLt; have hqd_lt := qD.isLt; have hc_lt := c.isLt
  have hxor_split :
      (digTagNat (q.val % 16 % 4) ^^^ digTagNat ((q.val % 16 + qD.val % 16 + c.val) % 16 % 4)) =
        (digTagNat ((q.val % 16 + 1) % 4) ^^^ digTagNat ((q.val % 16 + 1 + qD.val % 16 + c.val) % 16 % 4)) ∧
      (digTagNat (q.val % 16 / 4 % 4) ^^^ digTagNat ((q.val % 16 + qD.val % 16 + c.val) % 16 / 4 % 4)) =
        (digTagNat ((q.val % 16 + 1) / 4 % 4) ^^^ digTagNat ((q.val % 16 + 1 + qD.val % 16 + c.val) % 16 / 4 % 4)) := by
    have htag2 : ∀ a b : ℕ, (tag2Nat a ^^^ tag2Nat b) % 4 = (digTagNat (a % 4) ^^^ digTagNat (b % 4)) ∧
        (tag2Nat a ^^^ tag2Nat b) / 4 = (digTagNat ((a / 4) % 4) ^^^ digTagNat ((b / 4) % 4)) := by
      intro a b
      have hdt : ∀ n : ℕ, digTagNat n < 4 := fun n => by unfold digTagNat; split_ifs <;> omega
      have h1 := hdt (a % 4); have h2 := hdt (b % 4)
      have h3 := hdt ((a / 4) % 4); have h4 := hdt ((b / 4) % 4)
      unfold tag2Nat
      generalize digTagNat (a % 4) = u0 at h1 ⊢
      generalize digTagNat (b % 4) = v0 at h2 ⊢
      generalize digTagNat ((a / 4) % 4) = u1 at h3 ⊢
      generalize digTagNat ((b / 4) % 4) = v1 at h4 ⊢
      interval_cases u0 <;> interval_cases v0 <;> interval_cases u1 <;> interval_cases v1 <;> decide
    have hL := htag2 (q.val % 16) ((q.val % 16 + qD.val % 16 + c.val) % 16)
    have hR := htag2 (q.val % 16 + 1) ((q.val % 16 + 1 + qD.val % 16 + c.val) % 16)
    exact ⟨by rw [← hL.1, ← hR.1, hxor], by rw [← hL.2, ← hR.2, hxor]⟩
  funext ⟨r, bt⟩
  have hq1_val : (q + 1).val = q.val + 1 := by
    simp only [Fin.val_add, Fin.val_one]; omega
  have hsum1 : (q + qD + ⟨c.val, by omega⟩).val = (q.val + qD.val + c.val) % 16384 := by
    simp only [Fin.val_add, Nat.mod_add_mod]
  have hsum2 : (q + 1 + qD + ⟨c.val, by omega⟩).val = (q.val + 1 + qD.val + c.val) % 16384 := by
    rw [fin_add4_val]; rfl
  unfold wordTag
  by_cases hr0 : r.val = 0
  · simp only [hr0, pow_zero, Nat.div_one, hq1_val, hsum1, hsum2,
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16384)]
    have hdx := digTag_eq_of_nat_xor hxor_split.1 bt
    have hm1 : q.val % 16 % 4 = q.val % 4 := by omega
    have hm2 : (q.val % 16 + qD.val % 16 + c.val) % 16 % 4 = (q.val + qD.val + c.val) % 4 := by omega
    have hm3 : (q.val % 16 + 1) % 4 = (q.val + 1) % 4 := by omega
    have hm4 : (q.val % 16 + 1 + qD.val % 16 + c.val) % 16 % 4 = (q.val + 1 + qD.val + c.val) % 4 := by omega
    simp only [Nat.mod_mod] at hdx
    simpa only [hm1, hm2, hm3, hm4] using hdx
  · by_cases hr1 : r.val = 1
    · simp only [hr1, pow_one, hq1_val, hsum1, hsum2]
      have hdx := digTag_eq_of_nat_xor hxor_split.2 bt
      have hm1 : q.val % 16 / 4 % 4 = q.val / 4 % 4 := by omega
      have hm2 : (q.val % 16 + qD.val % 16 + c.val) % 16 / 4 % 4 =
          (q.val + qD.val + c.val) % 16384 / 4 % 4 := by omega
      have hm3 : (q.val % 16 + 1) / 4 % 4 = (q.val + 1) / 4 % 4 := by omega
      have hm4 : (q.val % 16 + 1 + qD.val % 16 + c.val) % 16 / 4 % 4 =
          (q.val + 1 + qD.val + c.val) % 16384 / 4 % 4 := by omega
      simp only [Nat.mod_mod] at hdx
      simpa only [hm1, hm2, hm3, hm4] using hdx
    · have hr2 : 2 ≤ r.val := by omega
      have hpow_eq : 4 ^ r.val = 16 * 4 ^ (r.val - 2) := by
        conv_lhs => rw [show r.val = (r.val - 2) + 2 by omega, pow_add, mul_comm]; norm_num
      have hq_div : (q + 1).val / 4 ^ r.val = q.val / 4 ^ r.val := by
        rw [hq1_val, hpow_eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      have hs_div : (q + 1 + qD + ⟨c.val, by omega⟩).val / 4 ^ r.val =
          (q + qD + ⟨c.val, by omega⟩).val / 4 ^ r.val := by
        rw [hsum1, hsum2, hpow_eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1
        have hdiv16 : (q.val + 1 + qD.val + c.val) / 16 = (q.val + qD.val + c.val) / 16 := by omega
        have h16384 : ∀ m : ℕ, (m % 16384) / 16 = (m / 16) % 1024 := fun m => by omega
        rw [h16384, h16384, hdiv16]
      congr 1
      · congr 1; exact Fin.ext (by dsimp only; rw [hq_div])
      · congr 1; exact Fin.ext (by dsimp only; rw [hs_div])

def P0 (qD : Fin 16384) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
  𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2 + wordTag (q + qD) p.1 p.2)

def P1 (qD : Fin 16384) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
  𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2 + wordTag (q + qD + 1) p.1 p.2)

def QOf (same : Fin 16384 → Fin 2 → Fin 16384 → Prop) (c : Fin 2)
    (qD : Fin 16384) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
  𝔼 q : Fin 16384, flag (same qD c q ∧
    z0 = fun p => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2)

def μUpperOf (same : Fin 16384 → Fin 2 → Fin 16384 → Prop)
    (qD : Fin 16384) (a0 a1 ov0 ov1 : ℝ) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
  a0 * P0 qD z0 - ov0 * QOf same 0 qD z0 + a1 * P1 qD z0 - ov1 * QOf same 1 qD z0

private theorem count_fin_lt (N m : ℕ) [NeZero N] (hm : m ≤ N) :
    (𝔼 r : Fin N, flag (r.val < m)) = (m : ℝ) / (N : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  have ha : (∑ r : Fin N, flag (r.val < m)) =
      ((Finset.univ.filter (fun r : Fin N => r.val < m)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
  rw [ha]
  have hb : (Finset.univ.filter (fun r : Fin N => r.val < m)).card = m := by
    have hbij : (Finset.univ.filter (fun r : Fin N => r.val < m)) =
        (Finset.univ : Finset (Fin m)).image (fun k => ⟨k.val, by have := k.isLt; omega⟩) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hr => ⟨⟨r.val, hr⟩, Fin.ext rfl⟩,
        fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp only at this; have := k.isLt; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hb

private theorem count_fin262144_lt (m : ℕ) (hm : m ≤ 262144) :
    (𝔼 r : Fin 262144, flag (r.val < m)) = (m : ℝ) / 262144 := by
  simpa only [Nat.cast_ofNat] using count_fin_lt 262144 m hm

private theorem count_fin262144_Ico (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 262144) :
    (𝔼 r : Fin 262144, flag (a ≤ r.val ∧ r.val < b)) = ((b - a : ℕ) : ℝ) / 262144 := by
  have h1 := count_fin262144_lt a (hab.trans hb)
  have h2 := count_fin262144_lt b hb
  have hpt : ∀ r : Fin 262144, flag (r.val < a) + flag (a ≤ r.val ∧ r.val < b) = flag (r.val < b) := by
    intro r
    by_cases hlt : r.val < a
    · rw [flag_true hlt, flag_false (by omega), flag_true (by omega), add_zero]
    · by_cases hlt2 : r.val < b
      · rw [flag_false hlt, flag_true ⟨by omega, hlt2⟩, flag_true hlt2, zero_add]
      · rw [flag_false hlt, flag_false (by omega), flag_false hlt2, add_zero]
  have hsum : (𝔼 r : Fin 262144, flag (r.val < a)) +
      (𝔼 r : Fin 262144, flag (a ≤ r.val ∧ r.val < b)) = 𝔼 r : Fin 262144, flag (r.val < b) := by
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_congr rfl fun r _ => hpt r
  rw [h1, h2] at hsum
  rw [Nat.cast_sub hab]
  linarith

theorem μExact_le_μUpper_gen
    (same : Fin 16384 → Fin 2 → Fin 16384 → Prop)
    (hsame : ∀ qD c q, same qD c q →
      (fun p : Fin 7 × Bool => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2) =
      (fun p : Fin 7 × Bool => wordTag (q + 1) p.1 p.2 + wordTag (q + 1 + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2))
    (qD : Fin 16384) (rD : Fin 262144) (a0 a1 ov0 ov1 : ℝ)
    (ha0 : ((262144 - rD.val + 22272 : ℕ) : ℝ) / 262144 ≤ a0)
    (ha1 : ((rD.val + 22272 : ℕ) : ℝ) / 262144 ≤ a1)
    (hov0 : ov0 ≤ ((22272 - rD.val : ℕ) : ℝ) / 262144)
    (hov1 : ov1 ≤ ((rD.val + 22272 - 262144 : ℕ) : ℝ) / 262144)
    (z0 : Fin 7 × Bool → ZMod 2) :
    μExact qD rD z0 ≤ μUpperOf same qD a0 a1 ov0 ov1 z0 := by
  let T0 (q : Fin 16384) : Fin 7 × Bool → ZMod 2 := fun p => wordTag q p.1 p.2 + wordTag (q + qD) p.1 p.2
  let T1 (q : Fin 16384) : Fin 7 × Bool → ZMod 2 := fun p => wordTag q p.1 p.2 + wordTag (q + qD + 1) p.1 p.2
  have hpt : ∀ (q : Fin 16384) (r : Fin 262144),
      flag (reach1 qD rD q r z0) ≤
        flag (r.val < 262144 - rD.val) * flag (z0 = T0 q) +
        flag (262144 - 22272 ≤ r.val ∧ r.val < 262144) * flag (z0 = T0 (q + 1)) -
        flag (262144 - 22272 ≤ r.val ∧ r.val < 262144 - rD.val) * flag (same qD 0 q ∧ z0 = T0 q) +
        flag (262144 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) * flag (z0 = T1 q) +
        flag (524288 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) * flag (z0 = T1 (q + 1)) -
        flag (524288 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) * flag (same qD 1 q ∧ z0 = T1 q) := by
    intro q r
    have hr := r.isLt; have hrd := rD.isLt
    have hreach_imp : reach1 qD rD q r z0 →
        (r.val < 262144 - rD.val ∧ z0 = T0 q) ∨
        (262144 - 22272 ≤ r.val ∧ z0 = T0 (q + 1)) ∨
        (262144 - rD.val - 22272 ≤ r.val ∧ z0 = T1 q) ∨
        (524288 - rD.val - 22272 ≤ r.val ∧ z0 = T1 (q + 1)) := by
      rintro ⟨e, he⟩
      have helt := e.isLt
      by_cases hre : 262144 ≤ r.val + e.val
      · have hd1 : (r.val + e.val) / 262144 = 1 := by omega
        by_cases hre2 : 524288 ≤ r.val + rD.val + e.val
        · have hd2 : (r.val + rD.val + e.val) / 262144 = 2 := by omega
          right; right; right
          refine ⟨by omega, ?_⟩
          simpa only [hre, ↓reduceIte, hd1, hd2, show (⟨2 - 1, _⟩ : Fin 16384) = 1 from rfl] using he
        · have hd2 : (r.val + rD.val + e.val) / 262144 = 1 := by omega
          right; left
          refine ⟨by omega, ?_⟩
          simpa only [hre, ↓reduceIte, hd1, hd2, show (⟨1 - 1, _⟩ : Fin 16384) = 0 from rfl, add_zero] using he
      · have hd1 : (r.val + e.val) / 262144 = 0 := by omega
        by_cases hre2 : 262144 ≤ r.val + rD.val + e.val
        · have hd2 : (r.val + rD.val + e.val) / 262144 = 1 := by omega
          right; right; left
          refine ⟨by omega, ?_⟩
          simpa only [hre, ↓reduceIte, add_zero, hd1, hd2, show (⟨1 - 0, _⟩ : Fin 16384) = 1 from rfl] using he
        · have hd2 : (r.val + rD.val + e.val) / 262144 = 0 := by omega
          left
          refine ⟨by omega, ?_⟩
          simpa only [hre, ↓reduceIte, add_zero, hd1, hd2, show (⟨0 - 0, _⟩ : Fin 16384) = 0 from rfl] using he
    have hdedup0 : flag ((r.val < 262144 - rD.val ∧ z0 = T0 q) ∨ (262144 - 22272 ≤ r.val ∧ z0 = T0 (q + 1))) ≤
        flag (r.val < 262144 - rD.val) * flag (z0 = T0 q) +
        flag (262144 - 22272 ≤ r.val ∧ r.val < 262144) * flag (z0 = T0 (q + 1)) -
        flag (262144 - 22272 ≤ r.val ∧ r.val < 262144 - rD.val) * flag (same qD 0 q ∧ z0 = T0 q) := by
      by_cases hs : same qD 0 q ∧ z0 = T0 q
      · have hTeq : T0 q = T0 (q + 1) := by
          have := hsame qD 0 q hs.1
          simpa only [T0, Fin.val_zero, show (⟨0, by omega⟩ : Fin 16384) = 0 from rfl, add_zero] using this
        have hz1 : z0 = T0 (q + 1) := hs.2.trans hTeq
        by_cases h1 : r.val < 262144 - rD.val <;> by_cases h2 : 262144 - 22272 ≤ r.val <;>
          simp [flag, hs, hTeq, h1, h2, hr]
      · rw [flag_false hs, mul_zero, sub_zero]
        refine (flag_union id).trans (add_le_add ?_ ?_)
        · by_cases h1 : r.val < 262144 - rD.val <;> by_cases h2 : z0 = T0 q <;> simp [flag, h1, h2]
        · by_cases h1 : 262144 - 22272 ≤ r.val <;> by_cases h2 : z0 = T0 (q + 1) <;> simp [flag, h1, h2, hr]
    have hdedup1 : flag ((262144 - rD.val - 22272 ≤ r.val ∧ z0 = T1 q) ∨ (524288 - rD.val - 22272 ≤ r.val ∧ z0 = T1 (q + 1))) ≤
        flag (262144 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) * flag (z0 = T1 q) +
        flag (524288 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) * flag (z0 = T1 (q + 1)) -
        flag (524288 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) * flag (same qD 1 q ∧ z0 = T1 q) := by
      by_cases hs : same qD 1 q ∧ z0 = T1 q
      · have hTeq : T1 q = T1 (q + 1) := by
          have := hsame qD 1 q hs.1
          simpa only [T1, Fin.val_one, show (⟨1, by omega⟩ : Fin 16384) = 1 from rfl] using this
        by_cases h1 : 262144 - rD.val - 22272 ≤ r.val <;> by_cases h2 : 524288 - rD.val - 22272 ≤ r.val
        · simp [flag, hs, hTeq, h1, h2, hr]
        · simp [flag, hs, hTeq, h1, h2, hr]
        · omega
        · simp [flag, hs, hTeq, h1, h2, hr]
      · rw [flag_false hs, mul_zero, sub_zero]
        refine (flag_union id).trans (add_le_add ?_ ?_)
        · by_cases h1 : 262144 - rD.val - 22272 ≤ r.val <;> by_cases h2 : z0 = T1 q <;> simp [flag, h1, h2, hr]
        · by_cases h1 : 524288 - rD.val - 22272 ≤ r.val <;> by_cases h2 : z0 = T1 (q + 1) <;> simp [flag, h1, h2, hr]
    have hunion : flag (reach1 qD rD q r z0) ≤
        flag ((r.val < 262144 - rD.val ∧ z0 = T0 q) ∨ (262144 - 22272 ≤ r.val ∧ z0 = T0 (q + 1))) +
        flag ((262144 - rD.val - 22272 ≤ r.val ∧ z0 = T1 q) ∨ (524288 - rD.val - 22272 ≤ r.val ∧ z0 = T1 (q + 1))) :=
      flag_union fun hr' => by
        rcases hreach_imp hr' with h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    linarith [hunion, hdedup0, hdedup1]
  unfold μExact
  rw [← Finset.univ_product_univ, Finset.expect_product]
  have h1 : (𝔼 q : Fin 16384, 𝔼 r : Fin 262144, flag (reach1 qD rD q r z0)) ≤
      𝔼 q : Fin 16384, 𝔼 r : Fin 262144,
        (flag (r.val < 262144 - rD.val) * flag (z0 = T0 q) +
         flag (262144 - 22272 ≤ r.val ∧ r.val < 262144) * flag (z0 = T0 (q + 1)) -
         flag (262144 - 22272 ≤ r.val ∧ r.val < 262144 - rD.val) * flag (same qD 0 q ∧ z0 = T0 q) +
         flag (262144 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) * flag (z0 = T1 q) +
         flag (524288 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) * flag (z0 = T1 (q + 1)) -
         flag (524288 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) * flag (same qD 1 q ∧ z0 = T1 q)) :=
    Finset.expect_le_expect fun q _ => Finset.expect_le_expect fun r _ => hpt q r
  refine h1.trans ?_
  have hc1 := count_fin262144_lt (262144 - rD.val) (by omega)
  have hc2 := count_fin262144_Ico (262144 - 22272) 262144 (by decide) le_rfl
  have hc3 : (𝔼 r : Fin 262144, flag (262144 - 22272 ≤ r.val ∧ r.val < 262144 - rD.val)) =
      ((22272 - rD.val : ℕ) : ℝ) / 262144 := by
    by_cases h : rD.val ≤ 22272
    · simpa only [show 262144 - rD.val - (262144 - 22272) = 22272 - rD.val by omega] using
        count_fin262144_Ico (262144 - 22272) (262144 - rD.val) (by omega) (by omega)
    · have h0 : 22272 - rD.val = 0 := by omega
      rw [h0, Nat.cast_zero, zero_div]
      have hf : ∀ r : Fin 262144, flag (262144 - 22272 ≤ r.val ∧ r.val < 262144 - rD.val) = 0 :=
        fun r => flag_false (by omega)
      simp [hf]
  have hc4 : (𝔼 r : Fin 262144, flag (262144 - rD.val - 22272 ≤ r.val ∧ r.val < 262144)) =
      ((min 262144 (rD.val + 22272) : ℕ) : ℝ) / 262144 := by
    simpa only [show 262144 - (262144 - rD.val - 22272) = min 262144 (rD.val + 22272) by have := rD.isLt; omega] using
      count_fin262144_Ico (262144 - rD.val - 22272) 262144 (by omega) le_rfl
  have hc5 : (𝔼 r : Fin 262144, flag (524288 - rD.val - 22272 ≤ r.val ∧ r.val < 262144)) =
      ((rD.val + 22272 - 262144 : ℕ) : ℝ) / 262144 := by
    by_cases h : 262144 ≤ rD.val + 22272
    · simpa only [show 262144 - (524288 - rD.val - 22272) = rD.val + 22272 - 262144 by have := rD.isLt; omega] using
        count_fin262144_Ico (524288 - rD.val - 22272) 262144 (by have := rD.isLt; omega) le_rfl
    · have h0 : rD.val + 22272 - 262144 = 0 := by omega
      rw [h0, Nat.cast_zero, zero_div]
      have hf : ∀ r : Fin 262144, flag (524288 - rD.val - 22272 ≤ r.val ∧ r.val < 262144) = 0 :=
        fun r => flag_false (by have := r.isLt; omega)
      simp_rw [hf]
      exact Fintype.expect_const 0
  have hsh0 : (𝔼 q : Fin 16384, flag (z0 = T0 (q + 1))) = P0 qD z0 :=
    Fintype.expect_equiv (Equiv.addRight (1 : Fin 16384)) _ _ (fun _ => rfl)
  have hsh1 : (𝔼 q : Fin 16384, flag (z0 = T1 (q + 1))) = P1 qD z0 :=
    Fintype.expect_equiv (Equiv.addRight (1 : Fin 16384)) _ _ (fun _ => rfl)
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.expect_mul,
    hc1, hc2, hc3, hc4, hc5, ← Finset.mul_expect, hsh0, hsh1]
  have hP0_nn : 0 ≤ P0 qD z0 := Finset.expect_nonneg fun _ _ => flag_nonneg _
  have hP1_nn : 0 ≤ P1 qD z0 := Finset.expect_nonneg fun _ _ => flag_nonneg _
  have hQ0_nn : 0 ≤ QOf same 0 qD z0 := Finset.expect_nonneg fun _ _ => flag_nonneg _
  have hQ1_nn : 0 ≤ QOf same 1 qD z0 := Finset.expect_nonneg fun _ _ => flag_nonneg _
  have hsum_a0 : ((262144 - rD.val : ℕ) : ℝ) / 262144 + ((262144 - (262144 - 22272) : ℕ) : ℝ) / 262144 =
      ((262144 - rD.val + 22272 : ℕ) : ℝ) / 262144 := by
    rw [← add_div]; congr 1; exact_mod_cast (by omega : (262144 - rD.val) + (262144 - (262144 - 22272)) = 262144 - rD.val + 22272)
  have hsum_a1 : ((min 262144 (rD.val + 22272) : ℕ) : ℝ) / 262144 + ((rD.val + 22272 - 262144 : ℕ) : ℝ) / 262144 =
      ((rD.val + 22272 : ℕ) : ℝ) / 262144 := by
    rw [← add_div]; congr 1; exact_mod_cast (by omega : min 262144 (rD.val + 22272) + (rD.val + 22272 - 262144) = rD.val + 22272)
  have hQ0_eq : (𝔼 q : Fin 16384, flag (same qD 0 q ∧ z0 = T0 q)) = QOf same 0 qD z0 := by
    refine Finset.expect_congr rfl fun q _ => ?_
    simp only [T0, Fin.val_zero, show (⟨0, by omega⟩ : Fin 16384) = 0 from rfl, add_zero]
  have hQ1_eq : (𝔼 q : Fin 16384, flag (same qD 1 q ∧ z0 = T1 q)) = QOf same 1 qD z0 := by
    refine Finset.expect_congr rfl fun q _ => ?_
    simp only [T1, Fin.val_one, show (⟨1, by omega⟩ : Fin 16384) = 1 from rfl]
  have hP0_def : (𝔼 q : Fin 16384, flag (z0 = T0 q)) = P0 qD z0 := rfl
  have hP1_def : (𝔼 q : Fin 16384, flag (z0 = T1 q)) = P1 qD z0 := rfl
  rw [hQ0_eq, hQ1_eq, hP0_def, hP1_def]
  change _ ≤ a0 * P0 qD z0 - ov0 * QOf same 0 qD z0 + a1 * P1 qD z0 - ov1 * QOf same 1 qD z0
  have hA0 : ((262144 - rD.val : ℕ) : ℝ) / 262144 * P0 qD z0 +
      ((262144 - (262144 - 22272) : ℕ) : ℝ) / 262144 * P0 qD z0 ≤ a0 * P0 qD z0 := by
    rw [← add_mul, hsum_a0]; exact mul_le_mul_of_nonneg_right ha0 hP0_nn
  have hA1 : ((min 262144 (rD.val + 22272) : ℕ) : ℝ) / 262144 * P1 qD z0 +
      ((rD.val + 22272 - 262144 : ℕ) : ℝ) / 262144 * P1 qD z0 ≤ a1 * P1 qD z0 := by
    rw [← add_mul, hsum_a1]; exact mul_le_mul_of_nonneg_right ha1 hP1_nn
  have hO0 : ov0 * QOf same 0 qD z0 ≤ ((22272 - rD.val : ℕ) : ℝ) / 262144 * QOf same 0 qD z0 :=
    mul_le_mul_of_nonneg_right hov0 hQ0_nn
  have hO1 : ov1 * QOf same 1 qD z0 ≤ ((rD.val + 22272 - 262144 : ℕ) : ℝ) / 262144 * QOf same 1 qD z0 :=
    mul_le_mul_of_nonneg_right hov1 hQ1_nn
  linarith

/-! ## Section 3: Exact Walsh transform of `μUpper` (`k`-digit induction + 1-digit / 2-digit heads) -/

private theorem chi_of_dot_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) = (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  have hz : ∀ x y : ZMod 2,
      (if x + y = 0 then (1 : ℤ) else -1) = (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by
    decide
  have h := congrArg (Int.cast (R := ℝ)) (hz a b)
  simpa only [Int.cast_mul, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_neg] using h

private theorem T2_eq_ite (dr : Fin 4) (ξ : Bool → ZMod 2) (cin cout : Fin 2) :
    (∑ u : Fin 4, if (u.val + dr.val + cin.val) / 4 = cout.val then
      chi ξ (fun b => digTag u b + digTag ⟨(u.val + dr.val + cin.val) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) =
    (T2Int dr.val (pack2 ξ).val cin.val cout.val : ℝ) := by
  rw [← T2_eq dr ξ cin cout]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : (u.val + dr.val + cin.val) / 4 = cout.val
  · rw [flag_true h, one_mul]; simp only [h, ↓reduceIte]; rfl
  · rw [flag_false h, zero_mul]; simp only [h, ↓reduceIte]

def wordTagK (k : ℕ) (q : ℕ) (r : Fin k) (b : Bool) : ZMod 2 :=
  digTag ⟨(q / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ b

theorem wordT2_walsh_k (k : ℕ) (qD : Fin (4 ^ k)) (c : Fin 2) (ξ : Fin k × Bool → ZMod 2) :
    (𝔼 q : Fin (4 ^ k),
      chi ξ (fun p => wordTagK k q.val p.1 p.2 + wordTagK k (q.val + qD.val + c.val) p.1 p.2)) =
    if c.val = 0 then (wordT2Vec k qD.val (fun r => pack2 (fun b => ξ (r, b)))).1
    else (wordT2Vec k qD.val (fun r => pack2 (fun b => ξ (r, b)))).2 := by
  induction k generalizing c with
  | zero =>
    simp only [wordT2Vec]
    have h0 : ∀ q : Fin (4 ^ 0), chi ξ (fun p : Fin 0 × Bool =>
        wordTagK 0 q.val p.1 p.2 + wordTagK 0 (q.val + qD.val + c.val) p.1 p.2) = 1 :=
      fun _ => by unfold chi dot; simp
    simp only [h0, Fintype.expect_const]; split_ifs <;> rfl
  | succ k ih =>
    let eqQ : Fin (4 ^ (k + 1)) ≃ Fin 4 × Fin (4 ^ k) :=
      { toFun := fun q => (⟨q.val % 4, Nat.mod_lt _ (by decide)⟩,
                           ⟨q.val / 4, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact q.isLt)⟩)
        invFun := fun p => ⟨p.1.val + 4 * p.2.val, by
          have := p.1.isLt; have := p.2.isLt; rw [pow_succ']; omega⟩
        left_inv := fun q => Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨d, q'⟩ => by
          have := d.isLt; have := q'.isLt
          exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
    let ξ0 : Bool → ZMod 2 := fun b => ξ (0, b)
    let ξ' : Fin k × Bool → ZMod 2 := fun p => ξ (p.1.succ, p.2)
    let qD0 : Fin 4 := ⟨qD.val % 4, Nat.mod_lt _ (by decide)⟩
    let qD' : Fin (4 ^ k) := ⟨qD.val / 4, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact qD.isLt)⟩
    have hchi_split : ∀ (u : Fin 4) (q' : Fin (4 ^ k)),
        let cout : Fin 2 := ⟨(u.val + qD0.val + c.val) / 4, by have := u.isLt; have := qD0.isLt; have := c.isLt; omega⟩
        chi ξ (fun p => wordTagK (k + 1) (u.val + 4 * q'.val) p.1 p.2 +
                        wordTagK (k + 1) (u.val + 4 * q'.val + qD.val + c.val) p.1 p.2) =
        chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + qD0.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) *
        chi ξ' (fun p => wordTagK k q'.val p.1 p.2 + wordTagK k (q'.val + qD'.val + cout.val) p.1 p.2) := by
      intro u q'
      dsimp only
      have hdot : dot ξ (fun p => wordTagK (k + 1) (u.val + 4 * q'.val) p.1 p.2 +
                                  wordTagK (k + 1) (u.val + 4 * q'.val + qD.val + c.val) p.1 p.2) =
          dot ξ0 (fun b => digTag u b + digTag ⟨(u.val + qD0.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) +
          dot ξ' (fun p => wordTagK k q'.val p.1 p.2 +
                           wordTagK k (q'.val + qD'.val + (u.val + qD0.val + c.val) / 4) p.1 p.2) := by
        unfold dot
        rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_prod_type]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          simp only [wordTagK, Fin.val_zero, pow_zero, Nat.div_one]
          have h1 : (u.val + 4 * q'.val) % 4 = u.val := by have := u.isLt; omega
          have h2 : (u.val + 4 * q'.val + qD.val + c.val) % 4 = (u.val + qD0.val + c.val) % 4 := by
            dsimp only [qD0]; omega
          simp only [h1, h2]
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
          congr 1
          simp only [wordTagK, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
          have h1 : (u.val + 4 * q'.val) / 4 = q'.val := by have := u.isLt; omega
          have h2 : (u.val + 4 * q'.val + qD.val + c.val) / 4 =
              q'.val + qD'.val + (u.val + qD0.val + c.val) / 4 := by
            dsimp only [qD0, qD']; omega
          simp only [h1, h2]
      unfold chi
      rw [hdot]
      exact chi_of_dot_add _ _
    rw [Fintype.expect_equiv eqQ _
      (fun p : Fin 4 × Fin (4 ^ k) =>
        chi ξ (fun t => wordTagK (k + 1) (p.1.val + 4 * p.2.val) t.1 t.2 +
                        wordTagK (k + 1) (p.1.val + 4 * p.2.val + qD.val + c.val) t.1 t.2))
      (fun q => by
        have hq : q.val % 4 + 4 * (q.val / 4) = q.val := by omega
        simp only [eqQ, Equiv.coe_fn_mk, hq])]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    have hinner : ∀ u : Fin 4,
        (𝔼 q' : Fin (4 ^ k),
          chi ξ (fun t => wordTagK (k + 1) (u.val + 4 * q'.val) t.1 t.2 +
                          wordTagK (k + 1) (u.val + 4 * q'.val + qD.val + c.val) t.1 t.2)) =
        chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + qD0.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) *
        (if (u.val + qD0.val + c.val) / 4 = 0 then (wordT2Vec k qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1
         else (wordT2Vec k qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2) := by
      intro u
      simp_rw [hchi_split u, ← Finset.mul_expect]
      congr 1
      exact ih qD' ⟨(u.val + qD0.val + c.val) / 4, by have := u.isLt; have := qD0.isLt; have := c.isLt; omega⟩ ξ'
    simp_rw [hinner]
    have hsplit_u : ∀ u : Fin 4,
        chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + qD0.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) *
        (if (u.val + qD0.val + c.val) / 4 = 0 then (wordT2Vec k qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1
         else (wordT2Vec k qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2) =
        (if (u.val + qD0.val + c.val) / 4 = 0 then
          chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + qD0.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) *
          (wordT2Vec k qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1 +
        (if (u.val + qD0.val + c.val) / 4 = 1 then
          chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + qD0.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) *
          (wordT2Vec k qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2 := by
      intro u
      have hdiv_lt : (u.val + qD0.val + c.val) / 4 < 2 := by have := u.isLt; have := qD0.isLt; have := c.isLt; omega
      by_cases h0 : (u.val + qD0.val + c.val) / 4 = 0
      · simp [h0]
      · have h1 : (u.val + qD0.val + c.val) / 4 = 1 := by omega
        simp [h1]
    simp_rw [hsplit_u, Finset.expect_add_distrib, ← Finset.expect_mul]
    have hT0 := T2_eq_ite qD0 ξ0 c 0
    have hT1 := T2_eq_ite qD0 ξ0 c 1
    simp only [Fin.val_zero] at hT0
    simp only [Fin.val_one] at hT1
    have hE0 : (𝔼 u : Fin 4, if (u.val + qD0.val + c.val) / 4 = 0 then
        chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + qD0.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) =
        (T2Int qD0.val (pack2 ξ0).val c.val 0 : ℝ) / 4 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat, hT0]
    have hE1 : (𝔼 u : Fin 4, if (u.val + qD0.val + c.val) / 4 = 1 then
        chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + qD0.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) =
        (T2Int qD0.val (pack2 ξ0).val c.val 1 : ℝ) / 4 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat, hT1]
    rw [hE0, hE1]
    have hmat : t2Mat qD0.val (pack2 ξ0).val =
        (T2Int qD0.val (pack2 ξ0).val 0 0, T2Int qD0.val (pack2 ξ0).val 0 1,
         T2Int qD0.val (pack2 ξ0).val 1 0, T2Int qD0.val (pack2 ξ0).val 1 1) := by
      generalize h1 : qD0 = d; generalize h2 : pack2 ξ0 = x
      fin_cases d <;> fin_cases x <;> decide
    change _ = if c.val = 0 then (t2Apply (qD.val % 4) (pack2 ξ0) (wordT2Vec k (qD.val / 4) (fun r => pack2 (fun b => ξ' (r, b))))).1
              else (t2Apply (qD.val % 4) (pack2 ξ0) (wordT2Vec k (qD.val / 4) (fun r => pack2 (fun b => ξ' (r, b))))).2
    have hqD0_val : qD.val % 4 = qD0.val := rfl
    have hqD'_val : qD.val / 4 = qD'.val := rfl
    rw [hqD0_val, hqD'_val]
    unfold t2Apply
    rw [hmat]
    fin_cases c
    · simp only [↓reduceIte]; ring
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; ring

private theorem SOne_eq (dr : Fin 4) (ξ : Bool → ZMod 2) (cin cout : Fin 2) :
    (∑ u : Fin 4,
      if u.val < 3 ∧ (u.val + dr.val + cin.val) / 4 = cout.val ∧
         (u.val + 1 + dr.val + cin.val) / 4 = cout.val ∧
         (digTagNat u.val ^^^ digTagNat ((u.val + dr.val + cin.val) % 4)) =
         (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + dr.val + cin.val) % 4))
      then chi ξ (fun b => digTag u b + digTag ⟨(u.val + dr.val + cin.val) % 4, Nat.mod_lt _ (by decide)⟩ b)
      else 0) = (SOneInt dr.val (pack2 ξ).val cin.val cout.val : ℝ) := by
  have h1 : ∀ u : Fin 4,
      chi ξ (fun b => digTag u b + digTag ⟨(u.val + dr.val + cin.val) % 4, Nat.mod_lt _ (by decide)⟩ b) =
      (sign2 (pack2 ξ).val (digTagNat u.val ^^^ digTagNat ((u.val + dr.val + cin.val) % 4)) : ℝ) :=
    fun u => chi_xor_digTag ξ u ⟨(u.val + dr.val + cin.val) % 4, Nat.mod_lt _ (by decide)⟩
  simp_rw [h1]
  have h3 : (∑ u : Fin 4,
      if u.val < 3 ∧ (u.val + dr.val + cin.val) / 4 = cout.val ∧
         (u.val + 1 + dr.val + cin.val) / 4 = cout.val ∧
         (digTagNat u.val ^^^ digTagNat ((u.val + dr.val + cin.val) % 4)) =
         (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + dr.val + cin.val) % 4))
      then (sign2 (pack2 ξ).val (digTagNat u.val ^^^ digTagNat ((u.val + dr.val + cin.val) % 4)) : ℝ)
      else 0) =
    ((∑ u : Fin 4,
      if u.val < 3 ∧ (u.val + dr.val + cin.val) / 4 = cout.val ∧
         (u.val + 1 + dr.val + cin.val) / 4 = cout.val ∧
         (digTagNat u.val ^^^ digTagNat ((u.val + dr.val + cin.val) % 4)) =
         (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + dr.val + cin.val) % 4))
      then sign2 (pack2 ξ).val (digTagNat u.val ^^^ digTagNat ((u.val + dr.val + cin.val) % 4))
      else 0 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [h3]
  congr 1
  generalize pack2 ξ = xir
  fin_cases dr <;> fin_cases xir <;> fin_cases cin <;> fin_cases cout <;> decide

private theorem chi_xor_tag2 (ξ0 ξ1 : Bool → ZMod 2) (u v : Fin 16) :
    chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                     digTag ⟨v.val % 4, Nat.mod_lt _ (by decide)⟩ b) *
    chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                     digTag ⟨(v.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b) =
    (sign4 ((pack2 ξ0).val + 4 * (pack2 ξ1).val) (tag2Nat u.val ^^^ tag2Nat v.val) : ℝ) := by
  have hc0 := chi_xor_digTag ξ0 ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ ⟨v.val % 4, Nat.mod_lt _ (by decide)⟩
  have hc1 := chi_xor_digTag ξ1 ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ ⟨(v.val / 4) % 4, Nat.mod_lt _ (by decide)⟩
  change chi ξ0 (digTag ⟨u.val % 4, _⟩ + digTag ⟨v.val % 4, _⟩) *
         chi ξ1 (digTag ⟨(u.val / 4) % 4, _⟩ + digTag ⟨(v.val / 4) % 4, _⟩) = _
  rw [hc0, hc1]
  have h1 : ∀ a b : ℕ, (tag2Nat a ^^^ tag2Nat b) % 4 = (digTagNat (a % 4) ^^^ digTagNat (b % 4)) ∧
      ((tag2Nat a ^^^ tag2Nat b) / 4) % 4 = (digTagNat ((a / 4) % 4) ^^^ digTagNat ((b / 4) % 4)) := by
    intro a b
    have hdt : ∀ n : ℕ, digTagNat n < 4 := fun n => by unfold digTagNat; split_ifs <;> omega
    have ha0 := hdt (a % 4); have hb0 := hdt (b % 4)
    have ha1 := hdt ((a / 4) % 4); have hb1 := hdt ((b / 4) % 4)
    unfold tag2Nat
    generalize digTagNat (a % 4) = x0 at ha0 ⊢; generalize digTagNat (b % 4) = y0 at hb0 ⊢
    generalize digTagNat ((a / 4) % 4) = x1 at ha1 ⊢; generalize digTagNat ((b / 4) % 4) = y1 at hb1 ⊢
    interval_cases x0 <;> interval_cases y0 <;> interval_cases x1 <;> interval_cases y1 <;> decide
  unfold sign4
  have hp0 : ((pack2 ξ0).val + 4 * (pack2 ξ1).val) % 4 = (pack2 ξ0).val := by have := (pack2 ξ0).isLt; omega
  have hp1 : (((pack2 ξ0).val + 4 * (pack2 ξ1).val) / 4) % 4 = (pack2 ξ1).val := by
    have := (pack2 ξ0).isLt; have := (pack2 ξ1).isLt; omega
  rw [hp0, hp1, (h1 u.val v.val).1, (h1 u.val v.val).2, Int.cast_mul]

private theorem T2Two_eq (dr2 : Fin 16) (ξ0 ξ1 : Bool → ZMod 2) (cin cout : Fin 2) :
    (∑ u : Fin 16,
      if (u.val + dr2.val + cin.val) / 16 = cout.val then
        chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                         digTag ⟨((u.val + dr2.val + cin.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
        chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                         digTag ⟨(((u.val + dr2.val + cin.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)
      else 0) = (T2TwoInt dr2.val ((pack2 ξ0).val + 4 * (pack2 ξ1).val) cin.val cout.val : ℝ) := by
  have h1 : ∀ u : Fin 16,
      chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                       digTag ⟨((u.val + dr2.val + cin.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
      chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                       digTag ⟨(((u.val + dr2.val + cin.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b) =
      (sign4 ((pack2 ξ0).val + 4 * (pack2 ξ1).val) (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) : ℝ) :=
    fun u => chi_xor_tag2 ξ0 ξ1 u ⟨(u.val + dr2.val + cin.val) % 16, Nat.mod_lt _ (by decide)⟩
  simp_rw [h1]
  have hcast : (∑ u : Fin 16,
      if (u.val + dr2.val + cin.val) / 16 = cout.val then
        (sign4 ((pack2 ξ0).val + 4 * (pack2 ξ1).val) (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) : ℝ)
      else 0) =
    ((∑ u : Fin 16,
      if (u.val + dr2.val + cin.val) / 16 = cout.val then
        sign4 ((pack2 ξ0).val + 4 * (pack2 ξ1).val) (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16))
      else 0 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [hcast]
  congr 1
  have hlt : (pack2 ξ0).val + 4 * (pack2 ξ1).val < 16 := by
    have := (pack2 ξ0).isLt; have := (pack2 ξ1).isLt; omega
  let xir2 : Fin 16 := ⟨(pack2 ξ0).val + 4 * (pack2 ξ1).val, hlt⟩
  change (∑ u : Fin 16, if (u.val + dr2.val + cin.val) / 16 = cout.val then
      sign4 xir2.val (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) else 0) =
    T2TwoInt dr2.val xir2.val cin.val cout.val
  have hall : ∀ (a b : Fin 16) (ci co : Fin 2),
      (∑ u : Fin 16, if (u.val + a.val + ci.val) / 16 = co.val then
        sign4 b.val (tag2Nat u.val ^^^ tag2Nat ((u.val + a.val + ci.val) % 16)) else 0) =
      T2TwoInt a.val b.val ci.val co.val := by
    decide +kernel
  exact hall dr2 xir2 cin cout

private theorem STwo_eq (dr2 : Fin 16) (ξ0 ξ1 : Bool → ZMod 2) (cin cout : Fin 2) :
    (∑ u : Fin 16,
      if u.val < 15 ∧ (u.val + dr2.val + cin.val) / 16 = cout.val ∧
         (u.val + 1 + dr2.val + cin.val) / 16 = cout.val ∧
         (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) =
         (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2.val + cin.val) % 16))
      then chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                            digTag ⟨((u.val + dr2.val + cin.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
           chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                            digTag ⟨(((u.val + dr2.val + cin.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)
      else 0) = (STwoInt dr2.val ((pack2 ξ0).val + 4 * (pack2 ξ1).val) cin.val cout.val : ℝ) := by
  have h1 : ∀ u : Fin 16,
      chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                       digTag ⟨((u.val + dr2.val + cin.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
      chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                       digTag ⟨(((u.val + dr2.val + cin.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b) =
      (sign4 ((pack2 ξ0).val + 4 * (pack2 ξ1).val) (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) : ℝ) :=
    fun u => chi_xor_tag2 ξ0 ξ1 u ⟨(u.val + dr2.val + cin.val) % 16, Nat.mod_lt _ (by decide)⟩
  simp_rw [h1]
  have hcast : (∑ u : Fin 16,
      if u.val < 15 ∧ (u.val + dr2.val + cin.val) / 16 = cout.val ∧
         (u.val + 1 + dr2.val + cin.val) / 16 = cout.val ∧
         (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) =
         (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2.val + cin.val) % 16))
      then (sign4 ((pack2 ξ0).val + 4 * (pack2 ξ1).val) (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) : ℝ)
      else 0) =
    ((∑ u : Fin 16,
      if u.val < 15 ∧ (u.val + dr2.val + cin.val) / 16 = cout.val ∧
         (u.val + 1 + dr2.val + cin.val) / 16 = cout.val ∧
         (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) =
         (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2.val + cin.val) % 16))
      then sign4 ((pack2 ξ0).val + 4 * (pack2 ξ1).val) (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16))
      else 0 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [hcast]
  congr 1
  have hlt : (pack2 ξ0).val + 4 * (pack2 ξ1).val < 16 := by
    have := (pack2 ξ0).isLt; have := (pack2 ξ1).isLt; omega
  let xir2 : Fin 16 := ⟨(pack2 ξ0).val + 4 * (pack2 ξ1).val, hlt⟩
  change (∑ u : Fin 16, if u.val < 15 ∧ (u.val + dr2.val + cin.val) / 16 = cout.val ∧
      (u.val + 1 + dr2.val + cin.val) / 16 = cout.val ∧
      (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) =
      (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2.val + cin.val) % 16)) then
      sign4 xir2.val (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2.val + cin.val) % 16)) else 0) =
    STwoInt dr2.val xir2.val cin.val cout.val
  have hall : ∀ (a b : Fin 16) (ci co : Fin 2),
      (∑ u : Fin 16, if u.val < 15 ∧ (u.val + a.val + ci.val) / 16 = co.val ∧
        (u.val + 1 + a.val + ci.val) / 16 = co.val ∧
        (tag2Nat u.val ^^^ tag2Nat ((u.val + a.val + ci.val) % 16)) =
        (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + a.val + ci.val) % 16)) then
        sign4 b.val (tag2Nat u.val ^^^ tag2Nat ((u.val + a.val + ci.val) % 16)) else 0) =
      STwoInt a.val b.val ci.val co.val := by
    decide +kernel
  exact hall dr2 xir2 cin cout

/-- Exact 1-digit Walsh transform of `μUpperOf same1`. -/
theorem walsh_μUpper1 (qD : Fin 16384) (a0 a1 ov0 ov1 : ℝ) (ξ : Fin 7 × Bool → ZMod 2) :
    let dr := qD.val % 4
    let xir := (pack2 (fun b => ξ (0, b))).val
    let η' : Fin 6 → Fin 4 := fun r => pack2 (fun b => ξ (r.succ, b))
    let w0 := (a0 * (T2Int dr xir 0 0 : ℝ) - ov0 * (SOneInt dr xir 0 0 : ℝ) +
               a1 * (T2Int dr xir 1 0 : ℝ) - ov1 * (SOneInt dr xir 1 0 : ℝ)) / 4
    let w1 := (a0 * (T2Int dr xir 0 1 : ℝ) - ov0 * (SOneInt dr xir 0 1 : ℝ) +
               a1 * (T2Int dr xir 1 1 : ℝ) - ov1 * (SOneInt dr xir 1 1 : ℝ)) / 4
    (∑ z0 : Fin 7 × Bool → ZMod 2, μUpperOf same1 qD a0 a1 ov0 ov1 z0 * chi ξ z0) =
      w0 * (wordT2Vec 6 (qD.val / 4) η').1 + w1 * (wordT2Vec 6 (qD.val / 4) η').2 := by
  dsimp only
  let drF : Fin 4 := ⟨qD.val % 4, Nat.mod_lt _ (by decide)⟩
  let qD' : Fin (4 ^ 6) := ⟨qD.val / 4, by have := qD.isLt; omega⟩
  let ξ0 : Bool → ZMod 2 := fun b => ξ (0, b)
  let ξ' : Fin 6 × Bool → ZMod 2 := fun p => ξ (p.1.succ, p.2)
  have hsum_single : ∀ (f : Fin 16384 → Prop) (g : Fin 16384 → (Fin 7 × Bool → ZMod 2)),
      (∑ z0 : Fin 7 × Bool → ZMod 2, (𝔼 q : Fin 16384, flag (f q ∧ z0 = g q)) * chi ξ z0) =
      𝔼 q : Fin 16384, flag (f q) * chi ξ (g q) := by
    intro f g
    simp_rw [Finset.expect_mul]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (g q)]
    · by_cases hf : f q <;> simp [flag, hf]
    · intro z0 _ hz0; rw [flag_false (fun h => hz0 h.2), zero_mul]
    · intro h; exact absurd (Finset.mem_univ (g q)) h
  have hchi1 : ∀ (c : Fin 2) (q : Fin 16384),
      chi ξ (fun t => wordTag q t.1 t.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) t.1 t.2) =
      chi ξ0 (fun b => digTag ⟨q.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                       digTag ⟨(q.val % 4 + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) *
      chi ξ' (fun t => wordTagK 6 (q.val / 4) t.1 t.2 +
                       wordTagK 6 (q.val / 4 + qD'.val + (q.val % 4 + drF.val + c.val) / 4) t.1 t.2) := by
    intro c q
    have hdot : dot ξ (fun t => wordTag q t.1 t.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) t.1 t.2) =
        dot ξ0 (fun b => digTag ⟨q.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                         digTag ⟨(q.val % 4 + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) +
        dot ξ' (fun t => wordTagK 6 (q.val / 4) t.1 t.2 +
                         wordTagK 6 (q.val / 4 + qD'.val + (q.val % 4 + drF.val + c.val) / 4) t.1 t.2) := by
      unfold dot
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_prod_type]
      congr 1
      · refine Finset.sum_congr rfl fun b _ => ?_
        congr 1; simp only [wordTag, Fin.val_zero, pow_zero, Nat.div_one, fin_add3_val]
        have h2 : (q.val + qD.val + c.val) % 16384 % 4 = (q.val % 4 + drF.val + c.val) % 4 := by
          dsimp only [drF]; omega
        simp only [h2]
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1; simp only [wordTag, wordTagK, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
          fin_add3_val]
        have h2 : ((q.val + qD.val + c.val) % 16384 / 4 / 4 ^ r.val) % 4 =
            ((q.val / 4 + qD'.val + (q.val % 4 + drF.val + c.val) / 4) / 4 ^ r.val) % 4 := by
          have hr6 := r.isLt
          have hpow : 4 ^ r.val * 4 ∣ 4096 := by
            rw [show (4096 : ℕ) = 4 ^ 6 by decide, ← pow_succ]
            exact pow_dvd_pow 4 (by omega)
          have hdiv : (q.val + qD.val + c.val) % 16384 / 4 =
              (q.val / 4 + qD'.val + (q.val % 4 + drF.val + c.val) / 4) % 4096 := by
            dsimp only [drF, qD']; omega
          rw [hdiv]
          obtain ⟨t, ht⟩ := hpow
          have hlt4 : 0 < 4 ^ r.val := pow_pos (by decide) _
          set m := q.val / 4 + qD'.val + (q.val % 4 + drF.val + c.val) / 4
          have h2' : m = 4 ^ r.val * (4 * (t * (m / 4096))) + m % 4096 := by
            calc m = 4096 * (m / 4096) + m % 4096 := (Nat.div_add_mod m 4096).symm
              _ = 4 ^ r.val * 4 * t * (m / 4096) + m % 4096 := by rw [ht]
              _ = 4 ^ r.val * (4 * (t * (m / 4096))) + m % 4096 := by ring
          have h1 : m / 4 ^ r.val = 4 * (t * (m / 4096)) + (m % 4096) / 4 ^ r.val := by
            conv_lhs => rw [h2']
            rw [Nat.mul_add_div hlt4]
          rw [h1, Nat.mul_add_mod]
        simp only [h2]
    unfold chi; rw [hdot]; exact chi_of_dot_add _ _
  let eqQ : Fin 16384 ≃ Fin 4 × Fin (4 ^ 6) :=
    { toFun := fun q => (⟨q.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨q.val / 4, by have := q.isLt; omega⟩)
      invFun := fun p => ⟨p.1.val + 4 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      left_inv := fun q => Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨u, q'⟩ => by
        have := u.isLt; have := q'.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
  have hsum_P : ∀ (c : Fin 2),
      (∑ z0 : Fin 7 × Bool → ZMod 2,
        (𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2)) * chi ξ z0) =
      ((T2Int drF.val (pack2 ξ0).val c.val 0 : ℝ) / 4) * (wordT2Vec 6 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1 +
      ((T2Int drF.val (pack2 ξ0).val c.val 1 : ℝ) / 4) * (wordT2Vec 6 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2 := by
    intro c
    have h1 := hsum_single (fun _ => True) (fun q p => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2)
    simp only [true_and, flag_true trivial, one_mul] at h1
    rw [h1]
    rw [Fintype.expect_equiv eqQ _ (fun p : Fin 4 × Fin (4 ^ 6) =>
      chi ξ0 (fun b => digTag p.1 b + digTag ⟨(p.1.val + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) *
      chi ξ' (fun t => wordTagK 6 p.2.val t.1 t.2 +
                       wordTagK 6 (p.2.val + qD'.val + (p.1.val + drF.val + c.val) / 4) t.1 t.2))
      (fun q => by rw [hchi1 c q]; rfl)]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    have hinner : ∀ u : Fin 4,
        (𝔼 q' : Fin (4 ^ 6),
          chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) *
          chi ξ' (fun t => wordTagK 6 q'.val t.1 t.2 +
                           wordTagK 6 (q'.val + qD'.val + (u.val + drF.val + c.val) / 4) t.1 t.2)) =
        (if (u.val + drF.val + c.val) / 4 = 0 then
          chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) *
          (wordT2Vec 6 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1 +
        (if (u.val + drF.val + c.val) / 4 = 1 then
          chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) *
          (wordT2Vec 6 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2 := by
      intro u
      rw [← Finset.mul_expect, wordT2_walsh_k 6 qD'
        ⟨(u.val + drF.val + c.val) / 4, by have := u.isLt; have := drF.isLt; have := c.isLt; omega⟩ ξ']
      have hdiv_lt : (u.val + drF.val + c.val) / 4 < 2 := by have := u.isLt; have := drF.isLt; have := c.isLt; omega
      by_cases h0 : (u.val + drF.val + c.val) / 4 = 0
      · simp [h0]
      · have h1 : (u.val + drF.val + c.val) / 4 = 1 := by omega
        simp [h1]
    simp_rw [hinner, Finset.expect_add_distrib, ← Finset.expect_mul,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
    have hT0 := T2_eq_ite drF ξ0 c 0
    have hT1 := T2_eq_ite drF ξ0 c 1
    simp only [Fin.val_zero] at hT0
    simp only [Fin.val_one] at hT1
    rw [hT0, hT1]
  have hsum_Q : ∀ (c : Fin 2),
      (∑ z0 : Fin 7 × Bool → ZMod 2, QOf same1 c qD z0 * chi ξ z0) =
      ((SOneInt drF.val (pack2 ξ0).val c.val 0 : ℝ) / 4) * (wordT2Vec 6 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1 +
      ((SOneInt drF.val (pack2 ξ0).val c.val 1 : ℝ) / 4) * (wordT2Vec 6 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2 := by
    intro c
    rw [show (∑ z0, QOf same1 c qD z0 * chi ξ z0) =
        𝔼 q : Fin 16384, flag (same1 qD c q) *
          chi ξ (fun p => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2) from
      hsum_single (same1 qD c) (fun q p => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2)]
    rw [Fintype.expect_equiv eqQ _ (fun p : Fin 4 × Fin (4 ^ 6) =>
      flag (p.1.val < 3 ∧ (p.1.val + drF.val + c.val) / 4 = (p.1.val + 1 + drF.val + c.val) / 4 ∧
        (digTagNat p.1.val ^^^ digTagNat ((p.1.val + drF.val + c.val) % 4)) =
        (digTagNat (p.1.val + 1) ^^^ digTagNat ((p.1.val + 1 + drF.val + c.val) % 4))) *
      (chi ξ0 (fun b => digTag p.1 b + digTag ⟨(p.1.val + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) *
       chi ξ' (fun t => wordTagK 6 p.2.val t.1 t.2 +
                        wordTagK 6 (p.2.val + qD'.val + (p.1.val + drF.val + c.val) / 4) t.1 t.2)))
      (fun q => by rw [hchi1 c q]; rfl)]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    have hinner : ∀ u : Fin 4,
        (𝔼 q' : Fin (4 ^ 6),
          flag (u.val < 3 ∧ (u.val + drF.val + c.val) / 4 = (u.val + 1 + drF.val + c.val) / 4 ∧
            (digTagNat u.val ^^^ digTagNat ((u.val + drF.val + c.val) % 4)) =
            (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + drF.val + c.val) % 4))) *
          (chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) *
           chi ξ' (fun t => wordTagK 6 q'.val t.1 t.2 +
                            wordTagK 6 (q'.val + qD'.val + (u.val + drF.val + c.val) / 4) t.1 t.2))) =
        (if u.val < 3 ∧ (u.val + drF.val + c.val) / 4 = 0 ∧ (u.val + 1 + drF.val + c.val) / 4 = 0 ∧
            (digTagNat u.val ^^^ digTagNat ((u.val + drF.val + c.val) % 4)) =
            (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + drF.val + c.val) % 4))
         then chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) *
          (wordT2Vec 6 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1 +
        (if u.val < 3 ∧ (u.val + drF.val + c.val) / 4 = 1 ∧ (u.val + 1 + drF.val + c.val) / 4 = 1 ∧
            (digTagNat u.val ^^^ digTagNat ((u.val + drF.val + c.val) % 4)) =
            (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + drF.val + c.val) % 4))
         then chi ξ0 (fun b => digTag u b + digTag ⟨(u.val + drF.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) *
          (wordT2Vec 6 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2 := by
      intro u
      simp_rw [← mul_assoc, ← Finset.mul_expect, wordT2_walsh_k 6 qD'
        ⟨(u.val + drF.val + c.val) / 4, by have := u.isLt; have := drF.isLt; have := c.isLt; omega⟩ ξ']
      have hdiv_lt : (u.val + drF.val + c.val) / 4 < 2 := by have := u.isLt; have := drF.isLt; have := c.isLt; omega
      by_cases h0 : (u.val + drF.val + c.val) / 4 = 0
      · simp only [h0, true_and, ↓reduceIte]
        have hne : ¬((0 : ℕ) = 1) := by decide
        simp only [hne, false_and, and_false, ↓reduceIte, zero_mul, add_zero]
        by_cases hp : u.val < 3 ∧ (u.val + 1 + drF.val + c.val) / 4 = 0 ∧
            (digTagNat u.val ^^^ digTagNat ((u.val + drF.val + c.val) % 4)) =
            (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + drF.val + c.val) % 4))
        · have hL : u.val < 3 ∧ 0 = (u.val + 1 + drF.val + c.val) / 4 ∧
              (digTagNat u.val ^^^ digTagNat ((u.val + drF.val + c.val) % 4)) =
              (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + drF.val + c.val) % 4)) :=
            ⟨hp.1, hp.2.1.symm, hp.2.2⟩
          rw [flag_true hL, ite_eq_left_iff.mpr (fun h => absurd hp h)]; ring
        · have hL : ¬(u.val < 3 ∧ 0 = (u.val + 1 + drF.val + c.val) / 4 ∧
              (digTagNat u.val ^^^ digTagNat ((u.val + drF.val + c.val) % 4)) =
              (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + drF.val + c.val) % 4))) :=
            fun h => hp ⟨h.1, h.2.1.symm, h.2.2⟩
          rw [flag_false hL, ite_eq_right_iff.mpr (fun h => absurd h hp)]; ring
      · have h1 : (u.val + drF.val + c.val) / 4 = 1 := by omega
        simp only [h1, true_and]
        have hne : ¬((1 : ℕ) = 0) := by decide
        simp only [hne, false_and, and_false, ↓reduceIte, zero_mul, zero_add]
        by_cases hp : u.val < 3 ∧ (u.val + 1 + drF.val + c.val) / 4 = 1 ∧
            (digTagNat u.val ^^^ digTagNat ((u.val + drF.val + c.val) % 4)) =
            (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + drF.val + c.val) % 4))
        · have hL : u.val < 3 ∧ 1 = (u.val + 1 + drF.val + c.val) / 4 ∧
              (digTagNat u.val ^^^ digTagNat ((u.val + drF.val + c.val) % 4)) =
              (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + drF.val + c.val) % 4)) :=
            ⟨hp.1, hp.2.1.symm, hp.2.2⟩
          rw [flag_true hL, ite_eq_left_iff.mpr (fun h => absurd hp h)]; ring
        · have hL : ¬(u.val < 3 ∧ 1 = (u.val + 1 + drF.val + c.val) / 4 ∧
              (digTagNat u.val ^^^ digTagNat ((u.val + drF.val + c.val) % 4)) =
              (digTagNat (u.val + 1) ^^^ digTagNat ((u.val + 1 + drF.val + c.val) % 4))) :=
            fun h => hp ⟨h.1, h.2.1.symm, h.2.2⟩
          rw [flag_false hL, ite_eq_right_iff.mpr (fun h => absurd h hp)]; ring
    simp_rw [hinner, Finset.expect_add_distrib, ← Finset.expect_mul,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
    have hS0 := SOne_eq drF ξ0 c 0
    have hS1 := SOne_eq drF ξ0 c 1
    simp only [Fin.val_zero] at hS0
    simp only [Fin.val_one] at hS1
    rw [hS0, hS1]
  unfold μUpperOf
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  have hP0 := hsum_P 0
  have hP1 := hsum_P 1
  simp only [Fin.val_zero, show (⟨0, by omega⟩ : Fin 16384) = 0 from rfl, add_zero] at hP0
  simp only [Fin.val_one, show (⟨1, by omega⟩ : Fin 16384) = 1 from rfl] at hP1
  change a0 * (∑ z0, P0 qD z0 * chi ξ z0) - ov0 * (∑ z0, QOf same1 0 qD z0 * chi ξ z0) +
         a1 * (∑ z0, P1 qD z0 * chi ξ z0) - ov1 * (∑ z0, QOf same1 1 qD z0 * chi ξ z0) = _
  rw [show (∑ z0, P0 qD z0 * chi ξ z0) = _ from hP0,
      show (∑ z0, P1 qD z0 * chi ξ z0) = _ from hP1,
      hsum_Q 0, hsum_Q 1]
  simp only [Fin.val_zero, Fin.val_one, drF, qD', ξ0, ξ']
  ring

/-- Exact 2-digit Walsh transform of `μUpperOf same2`. -/
theorem walsh_μUpper2 (qD : Fin 16384) (a0 a1 ov0 ov1 : ℝ) (ξ : Fin 7 × Bool → ZMod 2) :
    let dr2 := qD.val % 16
    let xir2 := (pack2 (fun b => ξ (0, b))).val + 4 * (pack2 (fun b => ξ (1, b))).val
    let η' : Fin 5 → Fin 4 := fun r => pack2 (fun b => ξ (r.succ.succ, b))
    let w0 := (a0 * (T2TwoInt dr2 xir2 0 0 : ℝ) - ov0 * (STwoInt dr2 xir2 0 0 : ℝ) +
               a1 * (T2TwoInt dr2 xir2 1 0 : ℝ) - ov1 * (STwoInt dr2 xir2 1 0 : ℝ)) / 16
    let w1 := (a0 * (T2TwoInt dr2 xir2 0 1 : ℝ) - ov0 * (STwoInt dr2 xir2 0 1 : ℝ) +
               a1 * (T2TwoInt dr2 xir2 1 1 : ℝ) - ov1 * (STwoInt dr2 xir2 1 1 : ℝ)) / 16
    (∑ z0 : Fin 7 × Bool → ZMod 2, μUpperOf same2 qD a0 a1 ov0 ov1 z0 * chi ξ z0) =
      w0 * (wordT2Vec 5 (qD.val / 16) η').1 + w1 * (wordT2Vec 5 (qD.val / 16) η').2 := by
  dsimp only
  let dr2F : Fin 16 := ⟨qD.val % 16, Nat.mod_lt _ (by decide)⟩
  let qD' : Fin (4 ^ 5) := ⟨qD.val / 16, by have := qD.isLt; omega⟩
  let ξ0 : Bool → ZMod 2 := fun b => ξ (0, b)
  let ξ1 : Bool → ZMod 2 := fun b => ξ (1, b)
  let ξ' : Fin 5 × Bool → ZMod 2 := fun p => ξ (p.1.succ.succ, p.2)
  have hsum_single : ∀ (f : Fin 16384 → Prop) (g : Fin 16384 → (Fin 7 × Bool → ZMod 2)),
      (∑ z0 : Fin 7 × Bool → ZMod 2, (𝔼 q : Fin 16384, flag (f q ∧ z0 = g q)) * chi ξ z0) =
      𝔼 q : Fin 16384, flag (f q) * chi ξ (g q) := by
    intro f g
    simp_rw [Finset.expect_mul]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (g q)]
    · by_cases hf : f q <;> simp [flag, hf]
    · intro z0 _ hz0; rw [flag_false (fun h => hz0 h.2), zero_mul]
    · intro h; exact absurd (Finset.mem_univ (g q)) h
  have hchi2 : ∀ (c : Fin 2) (q : Fin 16384),
      chi ξ (fun t => wordTag q t.1 t.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) t.1 t.2) =
      (chi ξ0 (fun b => digTag ⟨q.val % 16 % 4, Nat.mod_lt _ (by decide)⟩ b +
                        digTag ⟨((q.val % 16 + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
       chi ξ1 (fun b => digTag ⟨(q.val % 16 / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                        digTag ⟨(((q.val % 16 + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)) *
      chi ξ' (fun t => wordTagK 5 (q.val / 16) t.1 t.2 +
                       wordTagK 5 (q.val / 16 + qD'.val + (q.val % 16 + dr2F.val + c.val) / 16) t.1 t.2) := by
    intro c q
    have hdot : dot ξ (fun t => wordTag q t.1 t.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) t.1 t.2) =
        dot ξ0 (fun b => digTag ⟨q.val % 16 % 4, Nat.mod_lt _ (by decide)⟩ b +
                         digTag ⟨((q.val % 16 + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) +
        dot ξ1 (fun b => digTag ⟨(q.val % 16 / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                         digTag ⟨(((q.val % 16 + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b) +
        dot ξ' (fun t => wordTagK 5 (q.val / 16) t.1 t.2 +
                         wordTagK 5 (q.val / 16 + qD'.val + (q.val % 16 + dr2F.val + c.val) / 16) t.1 t.2) := by
      unfold dot
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_succ, Fintype.sum_prod_type, ← add_assoc]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          congr 1; simp only [wordTag, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_add, Nat.mod_add_mod]
          have h1 : q.val % 4 = q.val % 16 % 4 := by omega
          have h2 : (q.val + qD.val + c.val) % 16384 % 4 = (q.val % 16 + dr2F.val + c.val) % 16 % 4 := by
            dsimp only [dr2F]; omega
          simp only [h1, h2]
        · refine Finset.sum_congr rfl fun b _ => ?_
          congr 1; simp only [wordTag, Fin.val_succ, Fin.val_zero, zero_add, pow_one, Fin.val_add, Nat.mod_add_mod]
          have h1 : (q.val / 4) % 4 = (q.val % 16 / 4) % 4 := by omega
          have h2 : ((q.val + qD.val + c.val) % 16384 / 4) % 4 =
              ((q.val % 16 + dr2F.val + c.val) % 16 / 4) % 4 := by
            dsimp only [dr2F]; omega
          simp only [h1, h2]
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        simp only [wordTag, wordTagK, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
          Fin.val_add, Nat.mod_add_mod]
        have h1 : q.val / 4 / 4 = q.val / 16 := by omega
        have h2 : ((q.val + qD.val + c.val) % 16384 / 4 / 4 / 4 ^ r.val) % 4 =
            ((q.val / 16 + qD'.val + (q.val % 16 + dr2F.val + c.val) / 16) / 4 ^ r.val) % 4 := by
          have hr5 := r.isLt
          have hpow : 4 ^ r.val * 4 ∣ 1024 := by
            rw [show (1024 : ℕ) = 4 ^ 5 by decide, ← pow_succ]; exact pow_dvd_pow 4 (by omega)
          have hdiv : (q.val + qD.val + c.val) % 16384 / 4 / 4 =
              (q.val / 16 + qD'.val + (q.val % 16 + dr2F.val + c.val) / 16) % 1024 := by
            dsimp only [dr2F, qD']; omega
          rw [hdiv]
          obtain ⟨t, ht⟩ := hpow
          have hlt4 : 0 < 4 ^ r.val := pow_pos (by decide) _
          set m := q.val / 16 + qD'.val + (q.val % 16 + dr2F.val + c.val) / 16
          have h2' : m = 4 ^ r.val * (4 * (t * (m / 1024))) + m % 1024 := by
            calc m = 1024 * (m / 1024) + m % 1024 := (Nat.div_add_mod m 1024).symm
              _ = 4 ^ r.val * 4 * t * (m / 1024) + m % 1024 := by rw [ht]
              _ = 4 ^ r.val * (4 * (t * (m / 1024))) + m % 1024 := by ring
          have h1' : m / 4 ^ r.val = 4 * (t * (m / 1024)) + (m % 1024) / 4 ^ r.val := by
            conv_lhs => rw [h2']
            rw [Nat.mul_add_div hlt4]
          rw [h1', Nat.mul_add_mod]
        simp only [h1, h2]
    unfold chi; rw [hdot]
    rw [chi_of_dot_add, chi_of_dot_add]
  let eqQ : Fin 16384 ≃ Fin 16 × Fin (4 ^ 5) :=
    { toFun := fun q => (⟨q.val % 16, Nat.mod_lt _ (by decide)⟩, ⟨q.val / 16, by have := q.isLt; omega⟩)
      invFun := fun p => ⟨p.1.val + 16 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      left_inv := fun q => Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨u, q'⟩ => by
        have := u.isLt; have := q'.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
  have hsum_P : ∀ (c : Fin 2),
      (∑ z0 : Fin 7 × Bool → ZMod 2,
        (𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2)) * chi ξ z0) =
      ((T2TwoInt dr2F.val ((pack2 ξ0).val + 4 * (pack2 ξ1).val) c.val 0 : ℝ) / 16) *
        (wordT2Vec 5 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1 +
      ((T2TwoInt dr2F.val ((pack2 ξ0).val + 4 * (pack2 ξ1).val) c.val 1 : ℝ) / 16) *
        (wordT2Vec 5 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2 := by
    intro c
    have h1 := hsum_single (fun _ => True) (fun q p => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2)
    simp only [true_and, flag_true trivial, one_mul] at h1
    rw [h1]
    rw [Fintype.expect_equiv eqQ _ (fun p : Fin 16 × Fin (4 ^ 5) =>
      (chi ξ0 (fun b => digTag ⟨p.1.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                        digTag ⟨((p.1.val + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
       chi ξ1 (fun b => digTag ⟨(p.1.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                        digTag ⟨(((p.1.val + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)) *
      chi ξ' (fun t => wordTagK 5 p.2.val t.1 t.2 +
                       wordTagK 5 (p.2.val + qD'.val + (p.1.val + dr2F.val + c.val) / 16) t.1 t.2)) (fun q => hchi2 c q)]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    have hinner : ∀ u : Fin 16,
        (𝔼 q' : Fin (4 ^ 5),
          (chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                            digTag ⟨((u.val + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
           chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                            digTag ⟨(((u.val + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)) *
          chi ξ' (fun t => wordTagK 5 q'.val t.1 t.2 +
                           wordTagK 5 (q'.val + qD'.val + (u.val + dr2F.val + c.val) / 16) t.1 t.2)) =
        (if (u.val + dr2F.val + c.val) / 16 = 0 then
          chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                           digTag ⟨((u.val + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
          chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                           digTag ⟨(((u.val + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) *
          (wordT2Vec 5 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1 +
        (if (u.val + dr2F.val + c.val) / 16 = 1 then
          chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                           digTag ⟨((u.val + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
          chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                           digTag ⟨(((u.val + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b) else 0) *
          (wordT2Vec 5 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2 := by
      intro u
      rw [← Finset.mul_expect, wordT2_walsh_k 5 qD'
        ⟨(u.val + dr2F.val + c.val) / 16, by have := u.isLt; have := dr2F.isLt; have := c.isLt; omega⟩ ξ']
      have hdiv_lt : (u.val + dr2F.val + c.val) / 16 < 2 := by have := u.isLt; have := dr2F.isLt; have := c.isLt; omega
      by_cases h0 : (u.val + dr2F.val + c.val) / 16 = 0
      · simp [h0]
      · have h1 : (u.val + dr2F.val + c.val) / 16 = 1 := by omega
        simp [h1]
    simp_rw [hinner, Finset.expect_add_distrib, ← Finset.expect_mul,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
    have hT0 := T2Two_eq dr2F ξ0 ξ1 c 0
    have hT1 := T2Two_eq dr2F ξ0 ξ1 c 1
    simp only [Fin.val_zero] at hT0
    simp only [Fin.val_one] at hT1
    rw [hT0, hT1]
  have hsum_Q : ∀ (c : Fin 2),
      (∑ z0 : Fin 7 × Bool → ZMod 2, QOf same2 c qD z0 * chi ξ z0) =
      ((STwoInt dr2F.val ((pack2 ξ0).val + 4 * (pack2 ξ1).val) c.val 0 : ℝ) / 16) *
        (wordT2Vec 5 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1 +
      ((STwoInt dr2F.val ((pack2 ξ0).val + 4 * (pack2 ξ1).val) c.val 1 : ℝ) / 16) *
        (wordT2Vec 5 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2 := by
    intro c
    rw [show (∑ z0, QOf same2 c qD z0 * chi ξ z0) =
        𝔼 q : Fin 16384, flag (same2 qD c q) *
          chi ξ (fun p => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2) from
      hsum_single (same2 qD c) (fun q p => wordTag q p.1 p.2 + wordTag (q + qD + ⟨c.val, by have := c.isLt; omega⟩) p.1 p.2)]
    rw [Fintype.expect_equiv eqQ _ (fun p : Fin 16 × Fin (4 ^ 5) =>
      flag (p.1.val < 15 ∧ (p.1.val + dr2F.val + c.val) / 16 = (p.1.val + 1 + dr2F.val + c.val) / 16 ∧
        (tag2Nat p.1.val ^^^ tag2Nat ((p.1.val + dr2F.val + c.val) % 16)) =
        (tag2Nat (p.1.val + 1) ^^^ tag2Nat ((p.1.val + 1 + dr2F.val + c.val) % 16))) *
      ((chi ξ0 (fun b => digTag ⟨p.1.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                         digTag ⟨((p.1.val + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
        chi ξ1 (fun b => digTag ⟨(p.1.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                         digTag ⟨(((p.1.val + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)) *
       chi ξ' (fun t => wordTagK 5 p.2.val t.1 t.2 +
                        wordTagK 5 (p.2.val + qD'.val + (p.1.val + dr2F.val + c.val) / 16) t.1 t.2)))
      (fun q => by rw [hchi2 c q]; rfl)]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    have hinner : ∀ u : Fin 16,
        (𝔼 q' : Fin (4 ^ 5),
          flag (u.val < 15 ∧ (u.val + dr2F.val + c.val) / 16 = (u.val + 1 + dr2F.val + c.val) / 16 ∧
            (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2F.val + c.val) % 16)) =
            (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2F.val + c.val) % 16))) *
          ((chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                             digTag ⟨((u.val + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
            chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                             digTag ⟨(((u.val + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)) *
           chi ξ' (fun t => wordTagK 5 q'.val t.1 t.2 +
                            wordTagK 5 (q'.val + qD'.val + (u.val + dr2F.val + c.val) / 16) t.1 t.2))) =
        (if u.val < 15 ∧ (u.val + dr2F.val + c.val) / 16 = 0 ∧ (u.val + 1 + dr2F.val + c.val) / 16 = 0 ∧
            (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2F.val + c.val) % 16)) =
            (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2F.val + c.val) % 16))
         then chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                               digTag ⟨((u.val + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
              chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                               digTag ⟨(((u.val + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)
         else 0) * (wordT2Vec 5 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).1 +
        (if u.val < 15 ∧ (u.val + dr2F.val + c.val) / 16 = 1 ∧ (u.val + 1 + dr2F.val + c.val) / 16 = 1 ∧
            (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2F.val + c.val) % 16)) =
            (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2F.val + c.val) % 16))
         then chi ξ0 (fun b => digTag ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩ b +
                               digTag ⟨((u.val + dr2F.val + c.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ b) *
              chi ξ1 (fun b => digTag ⟨(u.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b +
                               digTag ⟨(((u.val + dr2F.val + c.val) % 16) / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)
         else 0) * (wordT2Vec 5 qD'.val (fun r => pack2 (fun b => ξ' (r, b)))).2 := by
      intro u
      simp_rw [← mul_assoc, ← Finset.mul_expect, wordT2_walsh_k 5 qD'
        ⟨(u.val + dr2F.val + c.val) / 16, by have := u.isLt; have := dr2F.isLt; have := c.isLt; omega⟩ ξ']
      have hdiv_lt : (u.val + dr2F.val + c.val) / 16 < 2 := by have := u.isLt; have := dr2F.isLt; have := c.isLt; omega
      by_cases h0 : (u.val + dr2F.val + c.val) / 16 = 0
      · simp only [h0, true_and, ↓reduceIte]
        have hne : ¬((0 : ℕ) = 1) := by decide
        simp only [hne, false_and, and_false, ↓reduceIte, zero_mul, add_zero]
        by_cases hp : u.val < 15 ∧ (u.val + 1 + dr2F.val + c.val) / 16 = 0 ∧
            (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2F.val + c.val) % 16)) =
            (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2F.val + c.val) % 16))
        · have hL : u.val < 15 ∧ 0 = (u.val + 1 + dr2F.val + c.val) / 16 ∧
              (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2F.val + c.val) % 16)) =
              (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2F.val + c.val) % 16)) :=
            ⟨hp.1, hp.2.1.symm, hp.2.2⟩
          rw [flag_true hL, ite_eq_left_iff.mpr (fun h => absurd hp h)]; ring
        · have hL : ¬(u.val < 15 ∧ 0 = (u.val + 1 + dr2F.val + c.val) / 16 ∧
              (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2F.val + c.val) % 16)) =
              (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2F.val + c.val) % 16))) :=
            fun h => hp ⟨h.1, h.2.1.symm, h.2.2⟩
          rw [flag_false hL, ite_eq_right_iff.mpr (fun h => absurd h hp)]; ring
      · have h1 : (u.val + dr2F.val + c.val) / 16 = 1 := by omega
        simp only [h1, true_and]
        have hne : ¬((1 : ℕ) = 0) := by decide
        simp only [hne, false_and, and_false, ↓reduceIte, zero_mul, zero_add]
        by_cases hp : u.val < 15 ∧ (u.val + 1 + dr2F.val + c.val) / 16 = 1 ∧
            (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2F.val + c.val) % 16)) =
            (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2F.val + c.val) % 16))
        · have hL : u.val < 15 ∧ 1 = (u.val + 1 + dr2F.val + c.val) / 16 ∧
              (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2F.val + c.val) % 16)) =
              (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2F.val + c.val) % 16)) :=
            ⟨hp.1, hp.2.1.symm, hp.2.2⟩
          rw [flag_true hL, ite_eq_left_iff.mpr (fun h => absurd hp h)]; ring
        · have hL : ¬(u.val < 15 ∧ 1 = (u.val + 1 + dr2F.val + c.val) / 16 ∧
              (tag2Nat u.val ^^^ tag2Nat ((u.val + dr2F.val + c.val) % 16)) =
              (tag2Nat (u.val + 1) ^^^ tag2Nat ((u.val + 1 + dr2F.val + c.val) % 16))) :=
            fun h => hp ⟨h.1, h.2.1.symm, h.2.2⟩
          rw [flag_false hL, ite_eq_right_iff.mpr (fun h => absurd h hp)]; ring
    simp_rw [hinner, Finset.expect_add_distrib, ← Finset.expect_mul,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
    have hS0 := STwo_eq dr2F ξ0 ξ1 c 0
    have hS1 := STwo_eq dr2F ξ0 ξ1 c 1
    simp only [Fin.val_zero] at hS0
    simp only [Fin.val_one] at hS1
    rw [hS0, hS1]
  unfold μUpperOf
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  have hP0 := hsum_P 0
  have hP1 := hsum_P 1
  simp only [Fin.val_zero, show (⟨0, by omega⟩ : Fin 16384) = 0 from rfl, add_zero] at hP0
  simp only [Fin.val_one, show (⟨1, by omega⟩ : Fin 16384) = 1 from rfl] at hP1
  change a0 * (∑ z0, P0 qD z0 * chi ξ z0) - ov0 * (∑ z0, QOf same2 0 qD z0 * chi ξ z0) +
         a1 * (∑ z0, P1 qD z0 * chi ξ z0) - ov1 * (∑ z0, QOf same2 1 qD z0 * chi ξ z0) = _
  rw [show (∑ z0, P0 qD z0 * chi ξ z0) = _ from hP0,
      show (∑ z0, P1 qD z0 * chi ξ z0) = _ from hP1,
      hsum_Q 0, hsum_Q 1]
  simp only [Fin.val_zero, Fin.val_one, dr2F, qD', ξ0, ξ1, ξ']
  ring

/-! ## Section 4: `Fine4` (`≤ 1/2^3311`), `Fine6` (`≤ 1/2^3504`), and `area5` (`≤ 1/2^3407`) -/

def conv4Val (qD : Fin 16384) (a0 a1 ov0 ov1 : ℝ) : ℝ :=
  (1 / 16384 : ℝ) * ∑ ξ : Fin 7 × Bool → ZMod 2,
    (∑ z0 : Fin 7 × Bool → ZMod 2, μUpperOf same2 qD a0 a1 ov0 ov1 z0 * chi ξ z0) ^ 4

def conv6Val (qD : Fin 16384) (a0 a1 ov0 ov1 : ℝ) : ℝ :=
  (1 / 16384 : ℝ) * ∑ ξ : Fin 7 × Bool → ZMod 2,
    (∑ z0 : Fin 7 × Bool → ZMod 2, μUpperOf same1 qD a0 a1 ov0 ov1 z0 * chi ξ z0) ^ 6

theorem conv4Val_nonneg (qD : Fin 16384) (a0 a1 ov0 ov1 : ℝ) :
    0 ≤ conv4Val qD a0 a1 ov0 ov1 :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

theorem conv6Val_nonneg (qD : Fin 16384) (a0 a1 ov0 ov1 : ℝ) :
    0 ≤ conv6Val qD a0 a1 ov0 ov1 :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

private theorem foldl_polyAdd_eval (n : ℕ) (f : ℕ → List ℚ) (init : List ℚ) (x : ℝ) :
    polyEval ((List.range n).foldl (fun acc k => polyAdd acc (f k)) init) x =
      polyEval init x + ∑ k ∈ Finset.range n, polyEval (f k) x := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        polyEval_add, ih, Finset.sum_range_succ, add_assoc]

theorem avg_conv4Val_eq_polyEval (a0p a1p ov0p ov1p : List ℚ) (x : ℝ) :
    (𝔼 qD : Fin 16384, conv4Val qD (polyEval a0p x) (polyEval a1p x) (polyEval ov0p x) (polyEval ov1p x)) =
      polyEval (piecePoly2 4 v4Step5 a0p a1p ov0p ov1p) x := by
  let eqQ : Fin 16384 ≃ Fin 16 × Fin (4 ^ 5) :=
    { toFun := fun q => (⟨q.val % 16, Nat.mod_lt _ (by decide)⟩, ⟨q.val / 16, by have := q.isLt; omega⟩)
      invFun := fun p => ⟨p.1.val + 16 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      left_inv := fun q => Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨u, q'⟩ => by
        have := u.isLt; have := q'.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
  let eqXi : (Fin 7 × Bool → ZMod 2) ≃ Fin 16 × (Fin 5 → Fin 4) :=
    { toFun := fun ξ =>
        (⟨(pack2 (fun b => ξ (0, b))).val + 4 * (pack2 (fun b => ξ (1, b))).val,
          by have := (pack2 (fun b => ξ (0, b))).isLt; have := (pack2 (fun b => ξ (1, b))).isLt; omega⟩,
         fun r => pack2 (fun b => ξ (r.succ.succ, b)))
      invFun := fun p t =>
        if h0 : t.1 = 0 then unpack2 ⟨p.1.val % 4, Nat.mod_lt _ (by decide)⟩ t.2
        else if h1 : t.1 = 1 then unpack2 ⟨(p.1.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ t.2
        else unpack2 (p.2 ⟨t.1.val - 2, by have := t.1.isLt; omega⟩) t.2
      left_inv := fun ξ => by
        funext ⟨r, b⟩
        fin_cases r
        · have h1 : ((pack2 (fun b => ξ (0, b))).val + 4 * (pack2 (fun b => ξ (1, b))).val) % 4 =
              (pack2 (fun b => ξ (0, b))).val := by have := (pack2 (fun b => ξ (0, b))).isLt; omega
          have h2 : (⟨((pack2 (fun b => ξ (0, b))).val + 4 * (pack2 (fun b => ξ (1, b))).val) % 4,
              Nat.mod_lt _ (by decide)⟩ : Fin 4) = pack2 (fun b => ξ (0, b)) := Fin.ext h1
          dsimp only; rw [h2]; exact congrFun (unpack2_pack2 _) b
        · have h1 : (((pack2 (fun b => ξ (0, b))).val + 4 * (pack2 (fun b => ξ (1, b))).val) / 4) % 4 =
              (pack2 (fun b => ξ (1, b))).val := by
            have := (pack2 (fun b => ξ (0, b))).isLt; have := (pack2 (fun b => ξ (1, b))).isLt; omega
          have h2 : (⟨(((pack2 (fun b => ξ (0, b))).val + 4 * (pack2 (fun b => ξ (1, b))).val) / 4) % 4,
              Nat.mod_lt _ (by decide)⟩ : Fin 4) = pack2 (fun b => ξ (1, b)) := Fin.ext h1
          dsimp only; rw [h2]; exact congrFun (unpack2_pack2 _) b
        · exact congrFun (unpack2_pack2 _) b
        · exact congrFun (unpack2_pack2 _) b
        · exact congrFun (unpack2_pack2 _) b
        · exact congrFun (unpack2_pack2 _) b
        · exact congrFun (unpack2_pack2 _) b
      right_inv := fun ⟨xir2, η'⟩ => by
        refine Prod.ext (Fin.ext ?_) (by
          funext r; dsimp only
          have h0 : r.succ.succ ≠ 0 := Fin.succ_ne_zero _
          have h1 : r.succ.succ ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
          simp only [h0, h1, ↓reduceDIte, Fin.val_succ, show r.val + 1 + 1 - 2 = r.val by omega, Fin.eta]
          exact pack2_unpack2 (η' r))
        dsimp only
        have h0 : (pack2 (fun b => unpack2 ⟨xir2.val % 4, Nat.mod_lt _ (by decide)⟩ b)).val = xir2.val % 4 := by
          rw [pack2_unpack2]
        have h1 : (pack2 (fun b => unpack2 ⟨(xir2.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ b)).val = (xir2.val / 4) % 4 := by
          rw [pack2_unpack2]
        simp only [↓reduceDIte, show (1 : Fin 7) ≠ 0 by decide]
        rw [h0, h1]; have := xir2.isLt; omega }
  let a0 := polyEval a0p x; let a1 := polyEval a1p x
  let ov0 := polyEval ov0p x; let ov1 := polyEval ov1p x
  let w0f (dr2 xir2 : ℕ) : ℝ :=
    (a0 * (T2TwoInt dr2 xir2 0 0 : ℝ) - ov0 * (STwoInt dr2 xir2 0 0 : ℝ) +
     a1 * (T2TwoInt dr2 xir2 1 0 : ℝ) - ov1 * (STwoInt dr2 xir2 1 0 : ℝ)) / 16
  let w1f (dr2 xir2 : ℕ) : ℝ :=
    (a0 * (T2TwoInt dr2 xir2 0 1 : ℝ) - ov0 * (STwoInt dr2 xir2 0 1 : ℝ) +
     a1 * (T2TwoInt dr2 xir2 1 1 : ℝ) - ov1 * (STwoInt dr2 xir2 1 1 : ℝ)) / 16
  have hconv : ∀ qD : Fin 16384,
      conv4Val qD a0 a1 ov0 ov1 =
      (1 / 16384 : ℝ) * ∑ p : Fin 16 × (Fin 5 → Fin 4),
        (w0f (qD.val % 16) p.1.val * (wordT2Vec 5 (qD.val / 16) p.2).1 +
         w1f (qD.val % 16) p.1.val * (wordT2Vec 5 (qD.val / 16) p.2).2) ^ 4 := by
    intro qD
    unfold conv4Val
    congr 1
    exact Fintype.sum_equiv eqXi _ _ fun ξ => by
      rw [walsh_μUpper2 qD a0 a1 ov0 ov1 ξ]; rfl
  have hQ_eq : (𝔼 qD : Fin 16384, conv4Val qD a0 a1 ov0 ov1) =
      𝔼 qp : Fin 16 × Fin (4 ^ 5),
        (1 / 16384 : ℝ) * ∑ p : Fin 16 × (Fin 5 → Fin 4),
          (w0f qp.1.val p.1.val * (wordT2Vec 5 qp.2.val p.2).1 +
           w1f qp.1.val p.1.val * (wordT2Vec 5 qp.2.val p.2).2) ^ 4 :=
    Fintype.expect_equiv eqQ _ _ fun qD => hconv qD
  change (𝔼 qD : Fin 16384, conv4Val qD a0 a1 ov0 ov1) = _
  rw [hQ_eq]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  have hinner : ∀ dr2 : Fin 16,
      (𝔼 q' : Fin (4 ^ 5), (1 / 16384 : ℝ) * ∑ p : Fin 16 × (Fin 5 → Fin 4),
        (w0f dr2.val p.1.val * (wordT2Vec 5 q'.val p.2).1 +
         w1f dr2.val p.1.val * (wordT2Vec 5 q'.val p.2).2) ^ 4) =
      ∑ xir2 : Fin 16, ∑ k : Fin 5,
        (((Nat.choose 4 k.val : ℝ) / 16) * (v4Step5.getD k.val 0 : ℝ)) *
          (w0f dr2.val xir2.val ^ (4 - k.val) * w1f dr2.val xir2.val ^ k.val) := by
    intro dr2
    have hbin : ∀ (q' : Fin (4 ^ 5)) (xir2 : Fin 16) (η' : Fin 5 → Fin 4),
        (w0f dr2.val xir2.val * (wordT2Vec 5 q'.val η').1 +
         w1f dr2.val xir2.val * (wordT2Vec 5 q'.val η').2) ^ 4 =
        ∑ k : Fin 5, (Nat.choose 4 k.val : ℝ) *
          (w0f dr2.val xir2.val ^ (4 - k.val) * w1f dr2.val xir2.val ^ k.val) *
          ((wordT2Vec 5 q'.val η').1 ^ (4 - k.val) * (wordT2Vec 5 q'.val η').2 ^ k.val) := by
      intro q' xir2 η'
      rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_pow]; ring
    have hpt : ∀ q' : Fin (4 ^ 5),
        (1 / 16384 : ℝ) * ∑ p : Fin 16 × (Fin 5 → Fin 4),
          (w0f dr2.val p.1.val * (wordT2Vec 5 q'.val p.2).1 +
           w1f dr2.val p.1.val * (wordT2Vec 5 q'.val p.2).2) ^ 4 =
        ∑ xir2 : Fin 16, ∑ k : Fin 5,
          (((Nat.choose 4 k.val : ℝ) / 16) * (w0f dr2.val xir2.val ^ (4 - k.val) * w1f dr2.val xir2.val ^ k.val)) *
          ((1 / (4 : ℝ) ^ 5) * ∑ η' : Fin 5 → Fin 4,
            (wordT2Vec 5 q'.val η').1 ^ (4 - k.val) * (wordT2Vec 5 q'.val η').2 ^ k.val) := by
      intro q'
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xir2 _ => ?_
      simp_rw [hbin q' xir2]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η' _ => by ring
    simp_rw [hpt]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun xir2 _ => ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_expect]
    change _ * avgMonomial 4 5 k = _
    rw [avgMonomial_v4Step5 k]; ring
  simp_rw [hinner]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat, Finset.sum_div]
  have hrhs : polyEval (piecePoly2 4 v4Step5 a0p a1p ov0p ov1p) x =
      ∑ dr2 : Fin 16, ∑ xir2 : Fin 16, ∑ k : Fin 5,
        (((Nat.choose 4 k.val : ℝ) / 256) * (v4Step5.getD k.val 0 : ℝ)) *
          (w0f dr2.val xir2.val ^ (4 - k.val) * w1f dr2.val xir2.val ^ k.val) := by
    unfold piecePoly2
    have hstep3 : ∀ (dr2 xir2 : ℕ) (acc2 : List ℚ),
        let m00 := (T2TwoInt dr2 xir2 0 0 : ℚ); let m01 := (T2TwoInt dr2 xir2 0 1 : ℚ)
        let m10 := (T2TwoInt dr2 xir2 1 0 : ℚ); let m11 := (T2TwoInt dr2 xir2 1 1 : ℚ)
        let s00 := (STwoInt dr2 xir2 0 0 : ℚ); let s01 := (STwoInt dr2 xir2 0 1 : ℚ)
        let s10 := (STwoInt dr2 xir2 1 0 : ℚ); let s11 := (STwoInt dr2 xir2 1 1 : ℚ)
        let w0 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                              (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
        let w1 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                              (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
        polyEval ((List.range 5).foldl (fun acc3 k =>
          let coeff : ℚ := ((Nat.choose 4 k : ℚ) / 256) * v4Step5.getD k 0
          polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (4 - k)) (polyPow w1 k)))) acc2) x =
        polyEval acc2 x + ∑ k ∈ Finset.range 5,
          (((Nat.choose 4 k : ℝ) / 256) * (v4Step5.getD k 0 : ℝ)) *
            (w0f dr2 xir2 ^ (4 - k) * w1f dr2 xir2 ^ k) := by
      intro dr2 xir2 acc2
      dsimp only
      rw [foldl_polyAdd_eval]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [polyEval_scale, polyEval_mul, polyEval_pow, polyEval_add,
        Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
      have hw0 : (1 / 16 : ℝ) * (((T2TwoInt dr2 xir2 0 0 : ℝ) * polyEval a0p x + -(STwoInt dr2 xir2 0 0 : ℝ) * polyEval ov0p x) +
          ((T2TwoInt dr2 xir2 1 0 : ℝ) * polyEval a1p x + -(STwoInt dr2 xir2 1 0 : ℝ) * polyEval ov1p x)) = w0f dr2 xir2 := by
        dsimp only [w0f, a0, a1, ov0, ov1]; ring
      have hw1 : (1 / 16 : ℝ) * (((T2TwoInt dr2 xir2 0 1 : ℝ) * polyEval a0p x + -(STwoInt dr2 xir2 0 1 : ℝ) * polyEval ov0p x) +
          ((T2TwoInt dr2 xir2 1 1 : ℝ) * polyEval a1p x + -(STwoInt dr2 xir2 1 1 : ℝ) * polyEval ov1p x)) = w1f dr2 xir2 := by
        dsimp only [w1f, a0, a1, ov0, ov1]; ring
      rw [hw0, hw1]
    have hstep2 : ∀ (dr2 : ℕ) (acc : List ℚ),
        polyEval ((List.range 16).foldl (fun acc2 xir2 =>
          let m00 := (T2TwoInt dr2 xir2 0 0 : ℚ); let m01 := (T2TwoInt dr2 xir2 0 1 : ℚ)
          let m10 := (T2TwoInt dr2 xir2 1 0 : ℚ); let m11 := (T2TwoInt dr2 xir2 1 1 : ℚ)
          let s00 := (STwoInt dr2 xir2 0 0 : ℚ); let s01 := (STwoInt dr2 xir2 0 1 : ℚ)
          let s10 := (STwoInt dr2 xir2 1 0 : ℚ); let s11 := (STwoInt dr2 xir2 1 1 : ℚ)
          let w0 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                                (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
          let w1 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                                (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
          (List.range 5).foldl (fun acc3 k =>
            let coeff : ℚ := ((Nat.choose 4 k : ℚ) / 256) * v4Step5.getD k 0
            polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (4 - k)) (polyPow w1 k)))) acc2) acc) x =
        polyEval acc x + ∑ xir2 ∈ Finset.range 16, ∑ k ∈ Finset.range 5,
          (((Nat.choose 4 k : ℝ) / 256) * (v4Step5.getD k 0 : ℝ)) *
            (w0f dr2 xir2 ^ (4 - k) * w1f dr2 xir2 ^ k) := by
      intro dr2 acc
      have hind : ∀ n init,
          polyEval ((List.range n).foldl (fun acc2 xir2 =>
            let m00 := (T2TwoInt dr2 xir2 0 0 : ℚ); let m01 := (T2TwoInt dr2 xir2 0 1 : ℚ)
            let m10 := (T2TwoInt dr2 xir2 1 0 : ℚ); let m11 := (T2TwoInt dr2 xir2 1 1 : ℚ)
            let s00 := (STwoInt dr2 xir2 0 0 : ℚ); let s01 := (STwoInt dr2 xir2 0 1 : ℚ)
            let s10 := (STwoInt dr2 xir2 1 0 : ℚ); let s11 := (STwoInt dr2 xir2 1 1 : ℚ)
            let w0 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                                  (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
            let w1 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                                  (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
            (List.range 5).foldl (fun acc3 k =>
              let coeff : ℚ := ((Nat.choose 4 k : ℚ) / 256) * v4Step5.getD k 0
              polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (4 - k)) (polyPow w1 k)))) acc2) init) x =
          polyEval init x + ∑ xir2 ∈ Finset.range n, ∑ k ∈ Finset.range 5,
            (((Nat.choose 4 k : ℝ) / 256) * (v4Step5.getD k 0 : ℝ)) *
              (w0f dr2 xir2 ^ (4 - k) * w1f dr2 xir2 ^ k) := by
        intro n; induction n with
        | zero => intro init; simp
        | succ n ih =>
          intro init
          rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil,
              hstep3 dr2 n, ih, Finset.sum_range_succ (n := n), add_assoc]
      exact hind 16 acc
    have hind1 : ∀ n init,
        polyEval ((List.range n).foldl (fun acc dr2 =>
          (List.range 16).foldl (fun acc2 xir2 =>
            let m00 := (T2TwoInt dr2 xir2 0 0 : ℚ); let m01 := (T2TwoInt dr2 xir2 0 1 : ℚ)
            let m10 := (T2TwoInt dr2 xir2 1 0 : ℚ); let m11 := (T2TwoInt dr2 xir2 1 1 : ℚ)
            let s00 := (STwoInt dr2 xir2 0 0 : ℚ); let s01 := (STwoInt dr2 xir2 0 1 : ℚ)
            let s10 := (STwoInt dr2 xir2 1 0 : ℚ); let s11 := (STwoInt dr2 xir2 1 1 : ℚ)
            let w0 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                                  (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
            let w1 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                                  (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
            (List.range 5).foldl (fun acc3 k =>
              let coeff : ℚ := ((Nat.choose 4 k : ℚ) / 256) * v4Step5.getD k 0
              polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (4 - k)) (polyPow w1 k)))) acc2) acc) init) x =
        polyEval init x + ∑ dr2 ∈ Finset.range n, ∑ xir2 ∈ Finset.range 16, ∑ k ∈ Finset.range 5,
          (((Nat.choose 4 k : ℝ) / 256) * (v4Step5.getD k 0 : ℝ)) *
            (w0f dr2 xir2 ^ (4 - k) * w1f dr2 xir2 ^ k) := by
      intro n; induction n with
      | zero => intro init; simp
      | succ n ih =>
        intro init
        rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil,
            hstep2 n, ih, Finset.sum_range_succ (n := n), add_assoc]
    rw [hind1 16 [], polyEval_nil, zero_add, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun dr2 _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun xir2 _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hrhs]
  refine Finset.sum_congr rfl fun dr2 _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun xir2 _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem avg_conv6Val_eq_polyEval (a0p a1p ov0p ov1p : List ℚ) (x : ℝ) :
    (𝔼 qD : Fin 16384, conv6Val qD (polyEval a0p x) (polyEval a1p x) (polyEval ov0p x) (polyEval ov1p x)) =
      polyEval (piecePoly1 6 v6Step6 a0p a1p ov0p ov1p) x := by
  let eqQ : Fin 16384 ≃ Fin 4 × Fin (4 ^ 6) :=
    { toFun := fun q => (⟨q.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨q.val / 4, by have := q.isLt; omega⟩)
      invFun := fun p => ⟨p.1.val + 4 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      left_inv := fun q => Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨u, q'⟩ => by
        have := u.isLt; have := q'.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
  let eqXi : (Fin 7 × Bool → ZMod 2) ≃ Fin 4 × (Fin 6 → Fin 4) :=
    { toFun := fun ξ => (pack2 (fun b => ξ (0, b)), fun r => pack2 (fun b => ξ (r.succ, b)))
      invFun := fun p t =>
        if h0 : t.1 = 0 then unpack2 p.1 t.2
        else unpack2 (p.2 ⟨t.1.val - 1, by have := t.1.isLt; omega⟩) t.2
      left_inv := fun ξ => by
        funext ⟨r, b⟩
        fin_cases r <;> exact congrFun (unpack2_pack2 _) b
      right_inv := fun ⟨xir, η'⟩ => by
        refine Prod.ext (by simp only [↓reduceDIte]; exact pack2_unpack2 xir) (by
          funext r; dsimp only
          have h0 : r.succ ≠ 0 := Fin.succ_ne_zero _
          simp only [h0, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
          exact pack2_unpack2 (η' r)) }
  let a0 := polyEval a0p x; let a1 := polyEval a1p x
  let ov0 := polyEval ov0p x; let ov1 := polyEval ov1p x
  let w0f (dr xir : ℕ) : ℝ :=
    (a0 * (T2Int dr xir 0 0 : ℝ) - ov0 * (SOneInt dr xir 0 0 : ℝ) +
     a1 * (T2Int dr xir 1 0 : ℝ) - ov1 * (SOneInt dr xir 1 0 : ℝ)) / 4
  let w1f (dr xir : ℕ) : ℝ :=
    (a0 * (T2Int dr xir 0 1 : ℝ) - ov0 * (SOneInt dr xir 0 1 : ℝ) +
     a1 * (T2Int dr xir 1 1 : ℝ) - ov1 * (SOneInt dr xir 1 1 : ℝ)) / 4
  have hconv : ∀ qD : Fin 16384,
      conv6Val qD a0 a1 ov0 ov1 =
      (1 / 16384 : ℝ) * ∑ p : Fin 4 × (Fin 6 → Fin 4),
        (w0f (qD.val % 4) p.1.val * (wordT2Vec 6 (qD.val / 4) p.2).1 +
         w1f (qD.val % 4) p.1.val * (wordT2Vec 6 (qD.val / 4) p.2).2) ^ 6 := by
    intro qD; unfold conv6Val; congr 1
    exact Fintype.sum_equiv eqXi _ _ fun ξ => by
      rw [walsh_μUpper1 qD a0 a1 ov0 ov1 ξ]; rfl
  have hQ_eq : (𝔼 qD : Fin 16384, conv6Val qD a0 a1 ov0 ov1) =
      𝔼 qp : Fin 4 × Fin (4 ^ 6),
        (1 / 16384 : ℝ) * ∑ p : Fin 4 × (Fin 6 → Fin 4),
          (w0f qp.1.val p.1.val * (wordT2Vec 6 qp.2.val p.2).1 +
           w1f qp.1.val p.1.val * (wordT2Vec 6 qp.2.val p.2).2) ^ 6 :=
    Fintype.expect_equiv eqQ _ _ fun qD => hconv qD
  change (𝔼 qD : Fin 16384, conv6Val qD a0 a1 ov0 ov1) = _
  rw [hQ_eq]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  have hinner : ∀ dr : Fin 4,
      (𝔼 q' : Fin (4 ^ 6), (1 / 16384 : ℝ) * ∑ p : Fin 4 × (Fin 6 → Fin 4),
        (w0f dr.val p.1.val * (wordT2Vec 6 q'.val p.2).1 +
         w1f dr.val p.1.val * (wordT2Vec 6 q'.val p.2).2) ^ 6) =
      ∑ xir : Fin 4, ∑ k : Fin 7,
        (((Nat.choose 6 k.val : ℝ) / 4) * (v6Step6.getD k.val 0 : ℝ)) *
          (w0f dr.val xir.val ^ (6 - k.val) * w1f dr.val xir.val ^ k.val) := by
    intro dr
    have hbin : ∀ (q' : Fin (4 ^ 6)) (xir : Fin 4) (η' : Fin 6 → Fin 4),
        (w0f dr.val xir.val * (wordT2Vec 6 q'.val η').1 +
         w1f dr.val xir.val * (wordT2Vec 6 q'.val η').2) ^ 6 =
        ∑ k : Fin 7, (Nat.choose 6 k.val : ℝ) *
          (w0f dr.val xir.val ^ (6 - k.val) * w1f dr.val xir.val ^ k.val) *
          ((wordT2Vec 6 q'.val η').1 ^ (6 - k.val) * (wordT2Vec 6 q'.val η').2 ^ k.val) := by
      intro q' xir η'
      rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, mul_pow]; ring
    have hpt : ∀ q' : Fin (4 ^ 6),
        (1 / 16384 : ℝ) * ∑ p : Fin 4 × (Fin 6 → Fin 4),
          (w0f dr.val p.1.val * (wordT2Vec 6 q'.val p.2).1 +
           w1f dr.val p.1.val * (wordT2Vec 6 q'.val p.2).2) ^ 6 =
        ∑ xir : Fin 4, ∑ k : Fin 7,
          (((Nat.choose 6 k.val : ℝ) / 4) * (w0f dr.val xir.val ^ (6 - k.val) * w1f dr.val xir.val ^ k.val)) *
          ((1 / (4 : ℝ) ^ 6) * ∑ η' : Fin 6 → Fin 4,
            (wordT2Vec 6 q'.val η').1 ^ (6 - k.val) * (wordT2Vec 6 q'.val η').2 ^ k.val) := by
      intro q'
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xir _ => ?_
      simp_rw [hbin q' xir]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η' _ => by ring
    simp_rw [hpt]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun xir _ => ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_expect]
    change _ * avgMonomial 6 6 k = _
    rw [avgMonomial_v6Step6 k]; ring
  simp_rw [hinner]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat, Finset.sum_div]
  have hrhs : polyEval (piecePoly1 6 v6Step6 a0p a1p ov0p ov1p) x =
      ∑ dr : Fin 4, ∑ xir : Fin 4, ∑ k : Fin 7,
        (((Nat.choose 6 k.val : ℝ) / 16) * (v6Step6.getD k.val 0 : ℝ)) *
          (w0f dr.val xir.val ^ (6 - k.val) * w1f dr.val xir.val ^ k.val) := by
    unfold piecePoly1
    have hstep3 : ∀ (dr xir : ℕ) (acc2 : List ℚ),
        let m00 := (T2Int dr xir 0 0 : ℚ); let m01 := (T2Int dr xir 0 1 : ℚ)
        let m10 := (T2Int dr xir 1 0 : ℚ); let m11 := (T2Int dr xir 1 1 : ℚ)
        let s00 := (SOneInt dr xir 0 0 : ℚ); let s01 := (SOneInt dr xir 0 1 : ℚ)
        let s10 := (SOneInt dr xir 1 0 : ℚ); let s11 := (SOneInt dr xir 1 1 : ℚ)
        let w0 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                             (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
        let w1 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                             (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
        polyEval ((List.range 7).foldl (fun acc3 k =>
          let coeff : ℚ := ((Nat.choose 6 k : ℚ) / 16) * v6Step6.getD k 0
          polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (6 - k)) (polyPow w1 k)))) acc2) x =
        polyEval acc2 x + ∑ k ∈ Finset.range 7,
          (((Nat.choose 6 k : ℝ) / 16) * (v6Step6.getD k 0 : ℝ)) *
            (w0f dr xir ^ (6 - k) * w1f dr xir ^ k) := by
      intro dr xir acc2; dsimp only; rw [foldl_polyAdd_eval]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [polyEval_scale, polyEval_mul, polyEval_pow, polyEval_add,
        Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
      have hw0 : (1 / 4 : ℝ) * (((T2Int dr xir 0 0 : ℝ) * polyEval a0p x + -(SOneInt dr xir 0 0 : ℝ) * polyEval ov0p x) +
          ((T2Int dr xir 1 0 : ℝ) * polyEval a1p x + -(SOneInt dr xir 1 0 : ℝ) * polyEval ov1p x)) = w0f dr xir := by
        dsimp only [w0f, a0, a1, ov0, ov1]; ring
      have hw1 : (1 / 4 : ℝ) * (((T2Int dr xir 0 1 : ℝ) * polyEval a0p x + -(SOneInt dr xir 0 1 : ℝ) * polyEval ov0p x) +
          ((T2Int dr xir 1 1 : ℝ) * polyEval a1p x + -(SOneInt dr xir 1 1 : ℝ) * polyEval ov1p x)) = w1f dr xir := by
        dsimp only [w1f, a0, a1, ov0, ov1]; ring
      rw [hw0, hw1]
    have hstep2 : ∀ (dr : ℕ) (acc : List ℚ),
        polyEval ((List.range 4).foldl (fun acc2 xir =>
          let m00 := (T2Int dr xir 0 0 : ℚ); let m01 := (T2Int dr xir 0 1 : ℚ)
          let m10 := (T2Int dr xir 1 0 : ℚ); let m11 := (T2Int dr xir 1 1 : ℚ)
          let s00 := (SOneInt dr xir 0 0 : ℚ); let s01 := (SOneInt dr xir 0 1 : ℚ)
          let s10 := (SOneInt dr xir 1 0 : ℚ); let s11 := (SOneInt dr xir 1 1 : ℚ)
          let w0 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                               (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
          let w1 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                               (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
          (List.range 7).foldl (fun acc3 k =>
            let coeff : ℚ := ((Nat.choose 6 k : ℚ) / 16) * v6Step6.getD k 0
            polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (6 - k)) (polyPow w1 k)))) acc2) acc) x =
        polyEval acc x + ∑ xir ∈ Finset.range 4, ∑ k ∈ Finset.range 7,
          (((Nat.choose 6 k : ℝ) / 16) * (v6Step6.getD k 0 : ℝ)) *
            (w0f dr xir ^ (6 - k) * w1f dr xir ^ k) := by
      intro dr acc
      have hind : ∀ n init,
          polyEval ((List.range n).foldl (fun acc2 xir =>
            let m00 := (T2Int dr xir 0 0 : ℚ); let m01 := (T2Int dr xir 0 1 : ℚ)
            let m10 := (T2Int dr xir 1 0 : ℚ); let m11 := (T2Int dr xir 1 1 : ℚ)
            let s00 := (SOneInt dr xir 0 0 : ℚ); let s01 := (SOneInt dr xir 0 1 : ℚ)
            let s10 := (SOneInt dr xir 1 0 : ℚ); let s11 := (SOneInt dr xir 1 1 : ℚ)
            let w0 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                                 (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
            let w1 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                                 (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
            (List.range 7).foldl (fun acc3 k =>
              let coeff : ℚ := ((Nat.choose 6 k : ℚ) / 16) * v6Step6.getD k 0
              polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (6 - k)) (polyPow w1 k)))) acc2) init) x =
          polyEval init x + ∑ xir ∈ Finset.range n, ∑ k ∈ Finset.range 7,
            (((Nat.choose 6 k : ℝ) / 16) * (v6Step6.getD k 0 : ℝ)) *
              (w0f dr xir ^ (6 - k) * w1f dr xir ^ k) := by
        intro n; induction n with
        | zero => intro init; simp
        | succ n ih =>
          intro init
          rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil,
              hstep3 dr n, ih, Finset.sum_range_succ (n := n), add_assoc]
      exact hind 4 acc
    have hind1 : ∀ n init,
        polyEval ((List.range n).foldl (fun acc dr =>
          (List.range 4).foldl (fun acc2 xir =>
            let m00 := (T2Int dr xir 0 0 : ℚ); let m01 := (T2Int dr xir 0 1 : ℚ)
            let m10 := (T2Int dr xir 1 0 : ℚ); let m11 := (T2Int dr xir 1 1 : ℚ)
            let s00 := (SOneInt dr xir 0 0 : ℚ); let s01 := (SOneInt dr xir 0 1 : ℚ)
            let s10 := (SOneInt dr xir 1 0 : ℚ); let s11 := (SOneInt dr xir 1 1 : ℚ)
            let w0 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                                 (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
            let w1 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                                 (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
            (List.range 7).foldl (fun acc3 k =>
              let coeff : ℚ := ((Nat.choose 6 k : ℚ) / 16) * v6Step6.getD k 0
              polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (6 - k)) (polyPow w1 k)))) acc2) acc) init) x =
        polyEval init x + ∑ dr ∈ Finset.range n, ∑ xir ∈ Finset.range 4, ∑ k ∈ Finset.range 7,
          (((Nat.choose 6 k : ℝ) / 16) * (v6Step6.getD k 0 : ℝ)) *
            (w0f dr xir ^ (6 - k) * w1f dr xir ^ k) := by
      intro n; induction n with
      | zero => intro init; simp
      | succ n ih =>
        intro init
        rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil,
            hstep2 n, ih, Finset.sum_range_succ (n := n), add_assoc]
    rw [hind1 4 [], polyEval_nil, zero_add, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun dr _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun xir _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hrhs]
  refine Finset.sum_congr rfl fun dr _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun xir _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Single-coordinate exact 4-fold / 6-fold convolution of `μExact`. -/
def conv4Raw (w : Word) : ℝ :=
  ∑ z : Fin 4 → (Fin 7 × Bool → ZMod 2),
    flag ((∑ j : Fin 4, z j) = 0) * ∏ j : Fin 4, μExact (qDiff w) (rDiff w) (z j)

def conv6Raw (w : Word) : ℝ :=
  ∑ z : Fin 6 → (Fin 7 × Bool → ZMod 2),
    flag ((∑ j : Fin 6, z j) = 0) * ∏ j : Fin 6, μExact (qDiff w) (rDiff w) (z j)

theorem conv4Raw_nonneg (w : Word) : 0 ≤ conv4Raw w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (Finset.prod_nonneg fun _ _ => μExact_nonneg _ _ _)

theorem conv6Raw_nonneg (w : Word) : 0 ≤ conv6Raw w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (Finset.prod_nonneg fun _ _ => μExact_nonneg _ _ _)

def G4Space (Δ : Space) : ℝ := min 1 (∏ i : Suffix, conv4Raw (Δ i))
def G6Space (Δ : Space) : ℝ := min 1 (∏ i : Suffix, conv6Raw (Δ i))
def G5Space (Δ : Space) : ℝ := min 1 (∏ i : Suffix, Real.sqrt (conv4Raw (Δ i)) * Real.sqrt (conv6Raw (Δ i)))

def polyToSpace (z : Poly) : Space := fun i => (z (ix i) : Word)

def G4Poly (z : Poly) : ℝ := G4Space (polyToSpace z)
def G6Poly (z : Poly) : ℝ := G6Space (polyToSpace z)
def G5Poly (z : Poly) : ℝ := G5Space (polyToSpace z)

theorem area4_le_G4Space (x z : Space) : areaK 4 x z 0 ≤ G4Space (z - x) := by
  refine le_min (Finset.expect_le Finset.univ_nonempty fun _ _ => by unfold flag; split <;> norm_num) ?_
  simpa only [G4Space, conv4Raw, map_zero, Pi.zero_apply, Pi.sub_apply] using areaK_le_convK 4 x z 0

theorem area6_le_G6Space (x z : Space) : areaK 6 x z 0 ≤ G6Space (z - x) := by
  refine le_min (Finset.expect_le Finset.univ_nonempty fun _ _ => by unfold flag; split <;> norm_num) ?_
  simpa only [G6Space, conv6Raw, map_zero, Pi.zero_apply, Pi.sub_apply] using areaK_le_convK 6 x z 0

theorem area5_le_G5Space (x z : Space) (L : Marks) : areaK 5 x z L ≤ G5Space (z - x) := by
  refine le_min (Finset.expect_le Finset.univ_nonempty fun _ _ => by unfold flag; split <;> norm_num) ?_
  refine (areaK_le_convK 5 x z L).trans ?_
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (flag_nonneg _) (Finset.prod_nonneg fun _ _ => μExact_nonneg _ _ _)) fun i _ => ?_
  have hcs := conv5_le_sqrt_conv4_conv6 (μExact (qDiff (z i - x i)) (rDiff (z i - x i))) (flatMarks L i)
  rwa [← conv4_eq_fourier, ← conv6_eq_fourier] at hcs

/-- Widened single-word upper bounds `H4Word w` and `H6Word w` covering all `w' = w - δ` (`|δ| ≤ 98`). -/
def H4Word (w : Word) : ℝ :=
  let q := qDiff w; let r := (rDiff w).val
  let N : ℝ := 262144; let M : ℝ := 22370; let W : ℝ := 22272; let Wlo : ℝ := 22174
  let a0 := (N + M - (r : ℝ)) / N
  let a1 := (M + (r : ℝ)) / N
  let ov0 := if r < 22174 then (Wlo - (r : ℝ)) / N else 0
  let ov1 := if 262144 - 22174 ≤ r then ((r : ℝ) - (N - Wlo)) / N else 0
  let main := conv4Val q a0 a1 ov0 ov1
  let exLo := if r < 98 then conv4Val (q - 1) (M / N) ((N + W) / N) 0 (Wlo / N) else 0
  let exHi := if 262144 - 98 ≤ r then conv4Val (q + 1) ((N + W) / N) (M / N) (Wlo / N) 0 else 0
  main + exLo + exHi

def H6Word (w : Word) : ℝ :=
  let q := qDiff w; let r := (rDiff w).val
  let N : ℝ := 262144; let M : ℝ := 22370; let W : ℝ := 22272; let Wlo : ℝ := 22174
  let a0 := (N + M - (r : ℝ)) / N
  let a1 := (M + (r : ℝ)) / N
  let ov0 := if r < 22174 then (Wlo - (r : ℝ)) / N else 0
  let ov1 := if 262144 - 22174 ≤ r then ((r : ℝ) - (N - Wlo)) / N else 0
  let main := conv6Val q a0 a1 ov0 ov1
  let exLo := if r < 98 then conv6Val (q - 1) (M / N) ((N + W) / N) 0 (Wlo / N) else 0
  let exHi := if 262144 - 98 ≤ r then conv6Val (q + 1) ((N + W) / N) (M / N) (Wlo / N) 0 else 0
  main + exLo + exHi

theorem H4Word_nonneg (w : Word) : 0 ≤ H4Word w := by
  unfold H4Word; dsimp only
  refine add_nonneg (add_nonneg (conv4Val_nonneg _ _ _ _ _) ?_) ?_
  · split_ifs; exact conv4Val_nonneg _ _ _ _ _; exact le_rfl
  · split_ifs; exact conv4Val_nonneg _ _ _ _ _; exact le_rfl

theorem H6Word_nonneg (w : Word) : 0 ≤ H6Word w := by
  unfold H6Word; dsimp only
  refine add_nonneg (add_nonneg (conv6Val_nonneg _ _ _ _ _) ?_) ?_
  · split_ifs; exact conv6Val_nonneg _ _ _ _ _; exact le_rfl
  · split_ifs; exact conv6Val_nonneg _ _ _ _ _; exact le_rfl

private theorem word_close_cases (w w' : Word) (δ : ℤ) (hδ : |δ| ≤ 98)
    (hmod : (w.val : ℤ) ≡ (w'.val : ℤ) + δ [ZMOD 2 ^ 32]) :
    (qDiff w' = qDiff w ∧
      ((262144 - (rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ (262144 + 22370 - ((rDiff w).val : ℝ)) / 262144 ∧
      (((rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ (22370 + ((rDiff w).val : ℝ)) / 262144 ∧
      (if (rDiff w).val < 22174 then (22174 - ((rDiff w).val : ℝ)) / 262144 else 0) ≤
        ((22272 - (rDiff w').val : ℕ) : ℝ) / 262144 ∧
      (if 262144 - 22174 ≤ (rDiff w).val then (((rDiff w).val : ℝ) - (262144 - 22174)) / 262144 else 0) ≤
        (((rDiff w').val + 22272 - 262144 : ℕ) : ℝ) / 262144) ∨
    ((rDiff w).val < 98 ∧ qDiff w' = qDiff w - 1 ∧
      ((262144 - (rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ (22370 : ℝ) / 262144 ∧
      (((rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ ((262144 + 22272 : ℝ)) / 262144 ∧
      (0 : ℝ) ≤ ((22272 - (rDiff w').val : ℕ) : ℝ) / 262144 ∧
      (22174 : ℝ) / 262144 ≤ (((rDiff w').val + 22272 - 262144 : ℕ) : ℝ) / 262144) ∨
    (262144 - 98 ≤ (rDiff w).val ∧ qDiff w' = qDiff w + 1 ∧
      ((262144 - (rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ ((262144 + 22272 : ℝ)) / 262144 ∧
      (((rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ (22370 : ℝ) / 262144 ∧
      (22174 : ℝ) / 262144 ≤ ((22272 - (rDiff w').val : ℕ) : ℝ) / 262144 ∧
      (0 : ℝ) ≤ (((rDiff w').val + 22272 - 262144 : ℕ) : ℝ) / 262144) := by
  have hw := w.isLt; have hw' := w'.isLt
  have hδ1 : -98 ≤ δ ∧ δ ≤ 98 := abs_le.mp hδ
  have hrel : (w.val : ℤ) - (w'.val : ℤ) - δ = 0 ∨
      (w.val : ℤ) - (w'.val : ℤ) - δ = 2 ^ 32 ∨
      (w.val : ℤ) - (w'.val : ℤ) - δ = -(2 ^ 32 : ℤ) := by
    unfold Int.ModEq at hmod
    have hdvd : (2 ^ 32 : ℤ) ∣ (w.val : ℤ) - ((w'.val : ℤ) + δ) :=
      Int.modEq_iff_dvd.mp hmod.symm
    rcases hdvd with ⟨k, hk⟩
    have hlo : -2 ^ 32 - 98 < (w.val : ℤ) - ((w'.val : ℤ) + δ) := by omega
    have hhi : (w.val : ℤ) - ((w'.val : ℤ) + δ) < 2 ^ 32 + 98 := by omega
    have hk_range : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_range with rfl | rfl | rfl
    · right; right; linarith
    · left; linarith
    · right; left; linarith
  set q := qDiff w; set r := (rDiff w).val
  set q' := qDiff w'; set r' := (rDiff w').val
  have hwd : w.val = 262144 * q.val + r := (Nat.div_add_mod w.val 262144).symm
  have hwd' : w'.val = 262144 * q'.val + r' := (Nat.div_add_mod w'.val 262144).symm
  have hr : r < 262144 := (rDiff w).isLt; have hr' : r' < 262144 := (rDiff w').isLt
  have hq : q.val < 16384 := q.isLt; have hq' : q'.val < 16384 := q'.isLt
  have hcases : (q' = q ∧ (r : ℤ) - 98 ≤ (r' : ℤ) ∧ (r' : ℤ) ≤ (r : ℤ) + 98) ∨
      (r < 98 ∧ q' = q - 1 ∧ 262144 - 98 ≤ r') ∨
      (262144 - 98 ≤ r ∧ q' = q + 1 ∧ r' < 98) := by
    rcases hrel with h0 | hpos | hneg
    · by_cases hsame : q'.val = q.val
      · left; exact ⟨Fin.ext hsame, by omega, by omega⟩
      · by_cases hlt : q'.val < q.val
        · right; left
          have hqeq : q'.val + 1 = q.val := by omega
          refine ⟨by omega, Fin.ext ?_, by omega⟩
          rw [fin_sub_val_poly, fin16384_val_one]; omega
        · right; right
          have hqeq : q'.val = q.val + 1 := by omega
          refine ⟨by omega, Fin.ext ?_, by omega⟩
          rw [fin_add2_val, fin16384_val_one]; omega
    · right; right
      have hq0 : q.val = 16383 ∧ q'.val = 0 := by omega
      refine ⟨by omega, Fin.ext ?_, by omega⟩
      rw [fin_add2_val, fin16384_val_one]; omega
    · right; left
      have hq0 : q.val = 0 ∧ q'.val = 16383 := by omega
      refine ⟨by omega, Fin.ext ?_, by omega⟩
      rw [fin_sub_val_poly, fin16384_val_one]; omega
  rcases hcases with ⟨hqe, hr1, hr2⟩ | ⟨hrlt, hqe, hr'ge⟩ | ⟨hrge, hqe, hr'lt⟩
  · left
    have hr1R : (r : ℝ) - 98 ≤ (r' : ℝ) := by
      simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hr1
    have hr2R : (r' : ℝ) ≤ (r : ℝ) + 98 := by
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hr2
    refine ⟨hqe, ?_, ?_, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_sub hr'.le]; push_cast; linarith
    · rw [Nat.cast_add]; push_cast; linarith
    · split_ifs with hlt
      · rw [Nat.cast_sub (by omega : r' ≤ 22272)]; push_cast; linarith
      · positivity
    · split_ifs with hge
      · rw [Nat.cast_sub (by omega : 262144 ≤ r' + 22272), Nat.cast_add]; push_cast; linarith
      · positivity
  · right; left
    have hr'geR : (262144 : ℝ) - 98 ≤ (r' : ℝ) := by
      have h1 : ((262144 : ℕ) : ℝ) ≤ ((r' + 98 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at h1; linarith
    have hr'ltR : (r' : ℝ) ≤ 262144 := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hr'.le
    refine ⟨hrlt, hqe, ?_, ?_, by positivity, ?_⟩
    · rw [Nat.cast_add, Nat.cast_sub hr'.le]; push_cast; linarith
    · rw [Nat.cast_add]; push_cast; linarith
    · rw [Nat.cast_sub (by omega : 262144 ≤ r' + 22272), Nat.cast_add]; push_cast; linarith
  · right; right
    have hr'ltR : (r' : ℝ) ≤ 98 := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hr'lt.le
    refine ⟨hrge, hqe, ?_, ?_, ?_, by positivity⟩
    · rw [Nat.cast_add, Nat.cast_sub hr'.le]; push_cast; linarith
    · rw [Nat.cast_add]; push_cast; linarith
    · rw [Nat.cast_sub (by omega : r' ≤ 22272)]; push_cast; linarith

theorem conv4Raw_le_H4Word (w w' : Word) (δ : ℤ) (hδ : |δ| ≤ 98)
    (hmod : (w.val : ℤ) ≡ (w'.val : ℤ) + δ [ZMOD 2 ^ 32]) :
    conv4Raw w' ≤ H4Word w := by
  have hstep : ∀ a0 a1 ov0 ov1,
      ((262144 - (rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ a0 →
      (((rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ a1 →
      ov0 ≤ ((22272 - (rDiff w').val : ℕ) : ℝ) / 262144 →
      ov1 ≤ (((rDiff w').val + 22272 - 262144 : ℕ) : ℝ) / 262144 →
      conv4Raw w' ≤ conv4Val (qDiff w') a0 a1 ov0 ov1 := by
    intro a0 a1 ov0 ov1 ha0 ha1 hov0 hov1
    unfold conv4Raw conv4Val
    rw [← conv4_eq_fourier]
    refine Finset.sum_le_sum fun zv _ => mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => μExact_nonneg _ _ _) fun j _ =>
        μExact_le_μUpper_gen same2 same2_imp_tag_eq (qDiff w') (rDiff w') a0 a1 ov0 ov1 ha0 ha1 hov0 hov1 (zv j))
      (flag_nonneg _)
  unfold H4Word; dsimp only
  have hnn_main := conv4Val_nonneg (qDiff w) ((262144 + 22370 - ((rDiff w).val : ℝ)) / 262144)
    ((22370 + ((rDiff w).val : ℝ)) / 262144)
    (if (rDiff w).val < 22174 then (22174 - ((rDiff w).val : ℝ)) / 262144 else 0)
    (if 262144 - 22174 ≤ (rDiff w).val then (((rDiff w).val : ℝ) - (262144 - 22174)) / 262144 else 0)
  have hnn_lo : 0 ≤ (if (rDiff w).val < 98 then conv4Val (qDiff w - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144) else 0) := by
    split_ifs <;> [exact conv4Val_nonneg _ _ _ _ _; exact le_rfl]
  have hnn_hi : 0 ≤ (if 262144 - 98 ≤ (rDiff w).val then conv4Val (qDiff w + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0 else 0) := by
    split_ifs <;> [exact conv4Val_nonneg _ _ _ _ _; exact le_rfl]
  rcases word_close_cases w w' δ hδ hmod with ⟨hq, h1, h2, h3, h4⟩ | ⟨hrlt, hq, h1, h2, h3, h4⟩ | ⟨hrge, hq, h1, h2, h3, h4⟩
  · have h := hstep _ _ _ _ h1 h2 h3 h4; rw [hq] at h; linarith
  · have h := hstep _ _ _ _ h1 h2 h3 h4; rw [hq] at h
    simp only [hrlt, ↓reduceIte]; linarith
  · have h := hstep _ _ _ _ h1 h2 h3 h4; rw [hq] at h
    simp only [hrge, ↓reduceIte]; linarith

theorem conv6Raw_le_H6Word (w w' : Word) (δ : ℤ) (hδ : |δ| ≤ 98)
    (hmod : (w.val : ℤ) ≡ (w'.val : ℤ) + δ [ZMOD 2 ^ 32]) :
    conv6Raw w' ≤ H6Word w := by
  have hstep : ∀ a0 a1 ov0 ov1,
      ((262144 - (rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ a0 →
      (((rDiff w').val + 22272 : ℕ) : ℝ) / 262144 ≤ a1 →
      ov0 ≤ ((22272 - (rDiff w').val : ℕ) : ℝ) / 262144 →
      ov1 ≤ (((rDiff w').val + 22272 - 262144 : ℕ) : ℝ) / 262144 →
      conv6Raw w' ≤ conv6Val (qDiff w') a0 a1 ov0 ov1 := by
    intro a0 a1 ov0 ov1 ha0 ha1 hov0 hov1
    unfold conv6Raw conv6Val
    rw [← conv6_eq_fourier]
    refine Finset.sum_le_sum fun zv _ => mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => μExact_nonneg _ _ _) fun j _ =>
        μExact_le_μUpper_gen same1 same1_imp_tag_eq (qDiff w') (rDiff w') a0 a1 ov0 ov1 ha0 ha1 hov0 hov1 (zv j))
      (flag_nonneg _)
  unfold H6Word; dsimp only
  have hnn_main := conv6Val_nonneg (qDiff w) ((262144 + 22370 - ((rDiff w).val : ℝ)) / 262144)
    ((22370 + ((rDiff w).val : ℝ)) / 262144)
    (if (rDiff w).val < 22174 then (22174 - ((rDiff w).val : ℝ)) / 262144 else 0)
    (if 262144 - 22174 ≤ (rDiff w).val then (((rDiff w).val : ℝ) - (262144 - 22174)) / 262144 else 0)
  have hnn_lo : 0 ≤ (if (rDiff w).val < 98 then conv6Val (qDiff w - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144) else 0) := by
    split_ifs <;> [exact conv6Val_nonneg _ _ _ _ _; exact le_rfl]
  have hnn_hi : 0 ≤ (if 262144 - 98 ≤ (rDiff w).val then conv6Val (qDiff w + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0 else 0) := by
    split_ifs <;> [exact conv6Val_nonneg _ _ _ _ _; exact le_rfl]
  rcases word_close_cases w w' δ hδ hmod with ⟨hq, h1, h2, h3, h4⟩ | ⟨hrlt, hq, h1, h2, h3, h4⟩ | ⟨hrge, hq, h1, h2, h3, h4⟩
  · have h := hstep _ _ _ _ h1 h2 h3 h4; rw [hq] at h; linarith
  · have h := hstep _ _ _ _ h1 h2 h3 h4; rw [hq] at h
    simp only [hrlt, ↓reduceIte]; linarith
  · have h := hstep _ _ _ _ h1 h2 h3 h4; rw [hq] at h
    simp only [hrge, ↓reduceIte]; linarith

private theorem sum_fin262144_split (f1 f2 f3 : ℕ → ℝ) (f : Fin 262144 → ℝ)
    (h1 : ∀ r : Fin 262144, r.val < 22174 → f r = f1 r.val)
    (h2 : ∀ r : Fin 262144, 22174 ≤ r.val → r.val < 262144 - 22174 → f r = f2 r.val)
    (h3 : ∀ r : Fin 262144, 262144 - 22174 ≤ r.val → f r = f3 r.val) :
    (∑ r : Fin 262144, f r) =
      (∑ r ∈ Finset.Ico 0 22174, f1 r) +
      (∑ r ∈ Finset.Ico 22174 (262144 - 22174), f2 r) +
      (∑ r ∈ Finset.Ico (262144 - 22174) 262144, f3 r) := by
  let g : ℕ → ℝ := fun r =>
    if r < 22174 then f1 r else if r < 262144 - 22174 then f2 r else f3 r
  have hf : ∀ r : Fin 262144, f r = g r.val := fun r => by
    dsimp only [g]
    by_cases ha : r.val < 22174
    · simp only [ha, ↓reduceIte]; exact h1 r ha
    · by_cases hb : r.val < 262144 - 22174
      · simp only [ha, hb, ↓reduceIte]; exact h2 r (by omega) hb
      · simp only [ha, hb, ↓reduceIte]; exact h3 r (by omega)
  simp_rw [hf]
  rw [sum_fin_eq_sum_range g, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 262144 - 22174) (by omega : 262144 - 22174 ≤ 262144),
      ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 22174) (by omega : 22174 ≤ 262144 - 22174)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Ico] at hr; simp only [g, hr.2, ↓reduceIte]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have hna : ¬(r < 22174) := by omega
    simp only [g, hna, hr.2, ↓reduceIte]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have hna : ¬(r < 22174) := by omega
    have hnb : ¬(r < 262144 - 22174) := by omega
    simp only [g, hna, hnb, ↓reduceIte]

private theorem polyEval_const_eq_getD0 (p : List ℚ) :
    polyEval p 0 = (p.getD 0 0 : ℝ) := by
  cases p with
  | nil => simp [polyEval_nil]
  | cons a t => simp [polyEval_cons]

theorem expect_H4Word_eq_sym4WordBound :
    (𝔼 w : Word, H4Word w) = (sym4WordBound : ℝ) := by
  let splitW : Word ≃ Fin 16384 × Fin 262144 :=
    { toFun := fun w => (qDiff w, rDiff w)
      invFun := fun p => ⟨262144 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      left_inv := fun w => Fin.ext (by dsimp only [qDiff, rDiff]; omega)
      right_inv := fun ⟨q, r⟩ => by
        have := q.isLt; have := r.isLt
        exact Prod.ext (Fin.ext (by dsimp only [qDiff, rDiff]; omega)) (Fin.ext (by dsimp only [qDiff, rDiff]; omega)) }
  let N : ℕ := 262144; let W : ℕ := 22272; let M : ℕ := 22370; let Wlo : ℕ := 22174
  let Nq : ℚ := N
  let a0p : List ℚ := [((N + M : ℕ) : ℚ) / Nq, -1 / Nq]
  let a1p : List ℚ := [(M : ℚ) / Nq, 1 / Nq]
  let ov0p : List ℚ := [(Wlo : ℚ) / Nq, -1 / Nq]
  let ov1p : List ℚ := [-((N - Wlo : ℕ) : ℚ) / Nq, 1 / Nq]
  let p1 := piecePoly2 4 v4Step5 a0p a1p ov0p [0]
  let p2 := piecePoly2 4 v4Step5 a0p a1p [0] [0]
  let p3 := piecePoly2 4 v4Step5 a0p a1p [0] ov1p
  let pLo := piecePoly2 4 v4Step5 [(M : ℚ) / Nq] [((N + W : ℕ) : ℚ) / Nq] [0] [(Wlo : ℚ) / Nq]
  let pHi := piecePoly2 4 v4Step5 [((N + W : ℕ) : ℚ) / Nq] [(M : ℚ) / Nq] [(Wlo : ℚ) / Nq] [0]
  have heq_a0 : ∀ r : ℝ, polyEval a0p r = (262144 + 22370 - r) / 262144 := fun r => by
    simp only [a0p, Nq, N, M, polyEval_cons, polyEval_nil]; push_cast; ring
  have heq_a1 : ∀ r : ℝ, polyEval a1p r = (22370 + r) / 262144 := fun r => by
    simp only [a1p, Nq, N, M, polyEval_cons, polyEval_nil]; push_cast; ring
  have heq_ov0 : ∀ r : ℝ, polyEval ov0p r = (22174 - r) / 262144 := fun r => by
    simp only [ov0p, Nq, N, Wlo, polyEval_cons, polyEval_nil]; push_cast; ring
  have heq_ov1 : ∀ r : ℝ, polyEval ov1p r = (r - (262144 - 22174)) / 262144 := fun r => by
    simp only [ov1p, Nq, N, Wlo, polyEval_cons, polyEval_nil]; push_cast; ring
  have heq_z : ∀ r : ℝ, polyEval ([0] : List ℚ) r = 0 := fun r => by
    simp only [polyEval_cons, polyEval_nil, Rat.cast_zero, mul_zero, add_zero]
  rw [Fintype.expect_equiv splitW H4Word (fun qr : Fin 16384 × Fin 262144 =>
    conv4Val qr.1 ((262144 + 22370 - (qr.2.val : ℝ)) / 262144) ((22370 + (qr.2.val : ℝ)) / 262144)
      (if qr.2.val < 22174 then (22174 - (qr.2.val : ℝ)) / 262144 else 0)
      (if 262144 - 22174 ≤ qr.2.val then ((qr.2.val : ℝ) - (262144 - 22174)) / 262144 else 0) +
    (if qr.2.val < 98 then conv4Val (qr.1 - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144) else 0) +
    (if 262144 - 98 ≤ qr.2.val then conv4Val (qr.1 + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0 else 0))
    (fun _ => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  simp only [Finset.expect_add_distrib]
  have hmain : (𝔼 r : Fin 262144, 𝔼 q : Fin 16384,
      conv4Val q ((262144 + 22370 - (r.val : ℝ)) / 262144) ((22370 + (r.val : ℝ)) / 262144)
        (if r.val < 22174 then (22174 - (r.val : ℝ)) / 262144 else 0)
        (if 262144 - 22174 ≤ r.val then ((r.val : ℝ) - (262144 - 22174)) / 262144 else 0)) =
      (((polySumIco p1 0 22174 + polySumIco p2 22174 (262144 - 22174) + polySumIco p3 (262144 - 22174) 262144) / Nq : ℚ) : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
    have hsplit := sum_fin262144_split (fun r => polyEval p1 (r : ℝ)) (fun r => polyEval p2 (r : ℝ))
      (fun r => polyEval p3 (r : ℝ))
      (fun r : Fin 262144 => 𝔼 q : Fin 16384,
        conv4Val q ((262144 + 22370 - (r.val : ℝ)) / 262144) ((22370 + (r.val : ℝ)) / 262144)
          (if r.val < 22174 then (22174 - (r.val : ℝ)) / 262144 else 0)
          (if 262144 - 22174 ≤ r.val then ((r.val : ℝ) - (262144 - 22174)) / 262144 else 0))
      (fun r hr => by
        have hnb : ¬(262144 - 22174 ≤ r.val) := by omega
        simp only [hr, hnb, ↓reduceIte]
        simpa only [heq_a0, heq_a1, heq_ov0, heq_z] using avg_conv4Val_eq_polyEval a0p a1p ov0p [0] (r.val : ℝ))
      (fun r hr1 hr2 => by
        have hna : ¬(r.val < 22174) := by omega
        have hnb : ¬(262144 - 22174 ≤ r.val) := by omega
        simp only [hna, hnb, ↓reduceIte]
        simpa only [heq_a0, heq_a1, heq_z] using avg_conv4Val_eq_polyEval a0p a1p [0] [0] (r.val : ℝ))
      (fun r hr => by
        have hna : ¬(r.val < 22174) := by omega
        simp only [hna, hr, ↓reduceIte]
        simpa only [heq_a0, heq_a1, heq_ov1, heq_z] using avg_conv4Val_eq_polyEval a0p a1p [0] ov1p (r.val : ℝ))
    rw [hsplit]
    have hlen := piecePoly2_len_4
    rw [sum_Ico_polyEval 0 22174 p1 (by decide) hlen.1,
        sum_Ico_polyEval 22174 (262144 - 22174) p2 (by decide) hlen.2.1,
        sum_Ico_polyEval (262144 - 22174) 262144 p3 (by decide) hlen.2.2]
    simp only [Nq, N, Rat.cast_div, Rat.cast_add, Nat.cast_ofNat, Rat.cast_ofNat]
  have hlo : (𝔼 r : Fin 262144, 𝔼 q : Fin 16384,
      if r.val < 98 then conv4Val (q - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144) else 0) =
      ((98 : ℝ) / 262144) * (pLo.getD 0 0 : ℝ) := by
    have hsh : (𝔼 q : Fin 16384, conv4Val (q - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144)) =
        (pLo.getD 0 0 : ℝ) := by
      rw [expect_sub_group (1 : Fin 16384)
        (fun q => conv4Val q (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144))]
      have h := (avg_conv4Val_eq_polyEval [(M : ℚ) / Nq] [((N + W : ℕ) : ℚ) / Nq] [0] [(Wlo : ℚ) / Nq] 0).trans
        (polyEval_const_eq_getD0 pLo)
      refine (Finset.expect_congr rfl fun q _ => ?_).trans h
      congr 1 <;> simp only [polyEval_cons, polyEval_nil, Nq, N, W, M, Wlo, mul_zero, add_zero,
        Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_zero, Nat.cast_add, Nat.cast_ofNat]
    have hr_pt : ∀ r : Fin 262144,
        (𝔼 q : Fin 16384, if r.val < 98 then conv4Val (q - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144) else 0) =
        flag (r.val < 98) * (pLo.getD 0 0 : ℝ) := fun r => by
      by_cases hr : r.val < 98
      · rw [flag_true hr, one_mul]; simp only [hr, ↓reduceIte]; exact hsh
      · rw [flag_false hr, zero_mul]; simp only [hr, ↓reduceIte, Fintype.expect_const]
    simp_rw [hr_pt, ← Finset.expect_mul, count_fin262144_lt 98 (by decide), Nat.cast_ofNat]
  have hhi : (𝔼 r : Fin 262144, 𝔼 q : Fin 16384,
      if 262144 - 98 ≤ r.val then conv4Val (q + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0 else 0) =
      ((98 : ℝ) / 262144) * (pHi.getD 0 0 : ℝ) := by
    have hsh : (𝔼 q : Fin 16384, conv4Val (q + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0) =
        (pHi.getD 0 0 : ℝ) := by
      rw [expect_add_group (1 : Fin 16384)
        (fun q => conv4Val q ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0)]
      have h := (avg_conv4Val_eq_polyEval [((N + W : ℕ) : ℚ) / Nq] [(M : ℚ) / Nq] [(Wlo : ℚ) / Nq] [0] 0).trans
        (polyEval_const_eq_getD0 pHi)
      refine (Finset.expect_congr rfl fun q _ => ?_).trans h
      congr 1 <;> simp only [polyEval_cons, polyEval_nil, Nq, N, W, M, Wlo, mul_zero, add_zero,
        Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_zero, Nat.cast_add, Nat.cast_ofNat]
    have hr_pt : ∀ r : Fin 262144,
        (𝔼 q : Fin 16384, if 262144 - 98 ≤ r.val then conv4Val (q + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0 else 0) =
        flag (262144 - 98 ≤ r.val ∧ r.val < 262144) * (pHi.getD 0 0 : ℝ) := fun r => by
      have hrlt := r.isLt
      by_cases hr : 262144 - 98 ≤ r.val
      · rw [flag_true ⟨hr, hrlt⟩, one_mul]; simp only [hr, ↓reduceIte]; exact hsh
      · have hn : ¬(262144 - 98 ≤ r.val ∧ r.val < 262144) := fun h => hr h.1
        rw [flag_false hn, zero_mul]; simp only [hr, ↓reduceIte, Fintype.expect_const]
    simp_rw [hr_pt, ← Finset.expect_mul, count_fin262144_Ico (262144 - 98) 262144 (by omega) le_rfl]
    norm_num
  rw [hmain, hlo, hhi]
  have hdef : sym4WordBound =
      (polySumIco p1 0 Wlo + polySumIco p2 Wlo (N - Wlo) + polySumIco p3 (N - Wlo) N) / Nq +
      ((98 : ℚ) / Nq) * (pLo.getD 0 0 + pHi.getD 0 0) := rfl
  rw [hdef]
  change _ = ((((polySumIco p1 0 22174 + polySumIco p2 22174 (262144 - 22174) + polySumIco p3 (262144 - 22174) 262144) / (262144 : ℚ)) +
      ((98 : ℚ) / (262144 : ℚ)) * (pLo.getD 0 0 + pHi.getD 0 0) : ℚ) : ℝ)
  push_cast
  ring

theorem expect_H6Word_eq_sym6WordBound :
    (𝔼 w : Word, H6Word w) = (sym6WordBound : ℝ) := by
  let splitW : Word ≃ Fin 16384 × Fin 262144 :=
    { toFun := fun w => (qDiff w, rDiff w)
      invFun := fun p => ⟨262144 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      left_inv := fun w => Fin.ext (by dsimp only [qDiff, rDiff]; omega)
      right_inv := fun ⟨q, r⟩ => by
        have := q.isLt; have := r.isLt
        exact Prod.ext (Fin.ext (by dsimp only [qDiff, rDiff]; omega)) (Fin.ext (by dsimp only [qDiff, rDiff]; omega)) }
  let N : ℕ := 262144; let W : ℕ := 22272; let M : ℕ := 22370; let Wlo : ℕ := 22174
  let Nq : ℚ := N
  let a0p : List ℚ := [((N + M : ℕ) : ℚ) / Nq, -1 / Nq]
  let a1p : List ℚ := [(M : ℚ) / Nq, 1 / Nq]
  let ov0p : List ℚ := [(Wlo : ℚ) / Nq, -1 / Nq]
  let ov1p : List ℚ := [-((N - Wlo : ℕ) : ℚ) / Nq, 1 / Nq]
  let p1 := piecePoly1 6 v6Step6 a0p a1p ov0p [0]
  let p2 := piecePoly1 6 v6Step6 a0p a1p [0] [0]
  let p3 := piecePoly1 6 v6Step6 a0p a1p [0] ov1p
  let pLo := piecePoly1 6 v6Step6 [(M : ℚ) / Nq] [((N + W : ℕ) : ℚ) / Nq] [0] [(Wlo : ℚ) / Nq]
  let pHi := piecePoly1 6 v6Step6 [((N + W : ℕ) : ℚ) / Nq] [(M : ℚ) / Nq] [(Wlo : ℚ) / Nq] [0]
  have heq_a0 : ∀ r : ℝ, polyEval a0p r = (262144 + 22370 - r) / 262144 := fun r => by
    simp only [a0p, Nq, N, M, polyEval_cons, polyEval_nil]; push_cast; ring
  have heq_a1 : ∀ r : ℝ, polyEval a1p r = (22370 + r) / 262144 := fun r => by
    simp only [a1p, Nq, N, M, polyEval_cons, polyEval_nil]; push_cast; ring
  have heq_ov0 : ∀ r : ℝ, polyEval ov0p r = (22174 - r) / 262144 := fun r => by
    simp only [ov0p, Nq, N, Wlo, polyEval_cons, polyEval_nil]; push_cast; ring
  have heq_ov1 : ∀ r : ℝ, polyEval ov1p r = (r - (262144 - 22174)) / 262144 := fun r => by
    simp only [ov1p, Nq, N, Wlo, polyEval_cons, polyEval_nil]; push_cast; ring
  have heq_z : ∀ r : ℝ, polyEval ([0] : List ℚ) r = 0 := fun r => by
    simp only [polyEval_cons, polyEval_nil, Rat.cast_zero, mul_zero, add_zero]
  rw [Fintype.expect_equiv splitW H6Word (fun qr : Fin 16384 × Fin 262144 =>
    conv6Val qr.1 ((262144 + 22370 - (qr.2.val : ℝ)) / 262144) ((22370 + (qr.2.val : ℝ)) / 262144)
      (if qr.2.val < 22174 then (22174 - (qr.2.val : ℝ)) / 262144 else 0)
      (if 262144 - 22174 ≤ qr.2.val then ((qr.2.val : ℝ) - (262144 - 22174)) / 262144 else 0) +
    (if qr.2.val < 98 then conv6Val (qr.1 - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144) else 0) +
    (if 262144 - 98 ≤ qr.2.val then conv6Val (qr.1 + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0 else 0))
    (fun _ => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  simp only [Finset.expect_add_distrib]
  have hmain : (𝔼 r : Fin 262144, 𝔼 q : Fin 16384,
      conv6Val q ((262144 + 22370 - (r.val : ℝ)) / 262144) ((22370 + (r.val : ℝ)) / 262144)
        (if r.val < 22174 then (22174 - (r.val : ℝ)) / 262144 else 0)
        (if 262144 - 22174 ≤ r.val then ((r.val : ℝ) - (262144 - 22174)) / 262144 else 0)) =
      (((polySumIco p1 0 22174 + polySumIco p2 22174 (262144 - 22174) + polySumIco p3 (262144 - 22174) 262144) / Nq : ℚ) : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
    have hsplit := sum_fin262144_split (fun r => polyEval p1 (r : ℝ)) (fun r => polyEval p2 (r : ℝ))
      (fun r => polyEval p3 (r : ℝ))
      (fun r : Fin 262144 => 𝔼 q : Fin 16384,
        conv6Val q ((262144 + 22370 - (r.val : ℝ)) / 262144) ((22370 + (r.val : ℝ)) / 262144)
          (if r.val < 22174 then (22174 - (r.val : ℝ)) / 262144 else 0)
          (if 262144 - 22174 ≤ r.val then ((r.val : ℝ) - (262144 - 22174)) / 262144 else 0))
      (fun r hr => by
        have hnb : ¬(262144 - 22174 ≤ r.val) := by omega
        simp only [hr, hnb, ↓reduceIte]
        simpa only [heq_a0, heq_a1, heq_ov0, heq_z] using avg_conv6Val_eq_polyEval a0p a1p ov0p [0] (r.val : ℝ))
      (fun r hr1 hr2 => by
        have hna : ¬(r.val < 22174) := by omega
        have hnb : ¬(262144 - 22174 ≤ r.val) := by omega
        simp only [hna, hnb, ↓reduceIte]
        simpa only [heq_a0, heq_a1, heq_z] using avg_conv6Val_eq_polyEval a0p a1p [0] [0] (r.val : ℝ))
      (fun r hr => by
        have hna : ¬(r.val < 22174) := by omega
        simp only [hna, hr, ↓reduceIte]
        simpa only [heq_a0, heq_a1, heq_ov1, heq_z] using avg_conv6Val_eq_polyEval a0p a1p [0] ov1p (r.val : ℝ))
    rw [hsplit]
    have hlen := piecePoly1_len_6
    rw [sum_Ico_polyEval 0 22174 p1 (by decide) hlen.1,
        sum_Ico_polyEval 22174 (262144 - 22174) p2 (by decide) hlen.2.1,
        sum_Ico_polyEval (262144 - 22174) 262144 p3 (by decide) hlen.2.2]
    simp only [Nq, N, Rat.cast_div, Rat.cast_add, Nat.cast_ofNat, Rat.cast_ofNat]
  have hlo : (𝔼 r : Fin 262144, 𝔼 q : Fin 16384,
      if r.val < 98 then conv6Val (q - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144) else 0) =
      ((98 : ℝ) / 262144) * (pLo.getD 0 0 : ℝ) := by
    have hsh : (𝔼 q : Fin 16384, conv6Val (q - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144)) =
        (pLo.getD 0 0 : ℝ) := by
      rw [expect_sub_group (1 : Fin 16384)
        (fun q => conv6Val q (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144))]
      have h := (avg_conv6Val_eq_polyEval [(M : ℚ) / Nq] [((N + W : ℕ) : ℚ) / Nq] [0] [(Wlo : ℚ) / Nq] 0).trans
        (polyEval_const_eq_getD0 pLo)
      refine (Finset.expect_congr rfl fun q _ => ?_).trans h
      congr 1 <;> simp only [polyEval_cons, polyEval_nil, Nq, N, W, M, Wlo, mul_zero, add_zero,
        Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_zero, Nat.cast_add, Nat.cast_ofNat]
    have hr_pt : ∀ r : Fin 262144,
        (𝔼 q : Fin 16384, if r.val < 98 then conv6Val (q - 1) (22370 / 262144) ((262144 + 22272) / 262144) 0 (22174 / 262144) else 0) =
        flag (r.val < 98) * (pLo.getD 0 0 : ℝ) := fun r => by
      by_cases hr : r.val < 98
      · rw [flag_true hr, one_mul]; simp only [hr, ↓reduceIte]; exact hsh
      · rw [flag_false hr, zero_mul]; simp only [hr, ↓reduceIte, Fintype.expect_const]
    simp_rw [hr_pt, ← Finset.expect_mul, count_fin262144_lt 98 (by decide), Nat.cast_ofNat]
  have hhi : (𝔼 r : Fin 262144, 𝔼 q : Fin 16384,
      if 262144 - 98 ≤ r.val then conv6Val (q + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0 else 0) =
      ((98 : ℝ) / 262144) * (pHi.getD 0 0 : ℝ) := by
    have hsh : (𝔼 q : Fin 16384, conv6Val (q + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0) =
        (pHi.getD 0 0 : ℝ) := by
      rw [expect_add_group (1 : Fin 16384)
        (fun q => conv6Val q ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0)]
      have h := (avg_conv6Val_eq_polyEval [((N + W : ℕ) : ℚ) / Nq] [(M : ℚ) / Nq] [(Wlo : ℚ) / Nq] [0] 0).trans
        (polyEval_const_eq_getD0 pHi)
      refine (Finset.expect_congr rfl fun q _ => ?_).trans h
      congr 1 <;> simp only [polyEval_cons, polyEval_nil, Nq, N, W, M, Wlo, mul_zero, add_zero,
        Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_zero, Nat.cast_add, Nat.cast_ofNat]
    have hr_pt : ∀ r : Fin 262144,
        (𝔼 q : Fin 16384, if 262144 - 98 ≤ r.val then conv6Val (q + 1) ((262144 + 22272) / 262144) (22370 / 262144) (22174 / 262144) 0 else 0) =
        flag (262144 - 98 ≤ r.val ∧ r.val < 262144) * (pHi.getD 0 0 : ℝ) := fun r => by
      have hrlt := r.isLt
      by_cases hr : 262144 - 98 ≤ r.val
      · rw [flag_true ⟨hr, hrlt⟩, one_mul]; simp only [hr, ↓reduceIte]; exact hsh
      · have hn : ¬(262144 - 98 ≤ r.val ∧ r.val < 262144) := fun h => hr h.1
        rw [flag_false hn, zero_mul]; simp only [hr, ↓reduceIte, Fintype.expect_const]
    simp_rw [hr_pt, ← Finset.expect_mul, count_fin262144_Ico (262144 - 98) 262144 (by omega) le_rfl]
    norm_num
  rw [hmain, hlo, hhi]
  have hdef : sym6WordBound =
      (polySumIco p1 0 Wlo + polySumIco p2 Wlo (N - Wlo) + polySumIco p3 (N - Wlo) N) / Nq +
      ((98 : ℚ) / Nq) * (pLo.getD 0 0 + pHi.getD 0 0) := rfl
  rw [hdef]
  change _ = ((((polySumIco p1 0 22174 + polySumIco p2 22174 (262144 - 22174) + polySumIco p3 (262144 - 22174) 262144) / (262144 : ℚ)) +
      ((98 : ℚ) / (262144 : ℚ)) * (pLo.getD 0 0 + pHi.getD 0 0) : ℚ) : ℝ)
  push_cast
  ring

private theorem polyToSpace_val_modEq (z : Poly) (i : Suffix) :
    ((polyToSpace z i).val : ℤ) ≡ z (ix i) [ZMOD 2 ^ 32] := by
  unfold polyToSpace Int.ModEq
  rw [word_val_intCast, Int.emod_emod]

theorem polyToSpace_congr {x y : Poly} (h : ∀ j, x j ≡ y j [ZMOD 2 ^ 32]) :
    polyToSpace x = polyToSpace y := by
  funext i
  apply Fin.ext
  have hi := h (ix i)
  unfold Int.ModEq at hi
  have hx := word_val_intCast (x (ix i))
  have hy := word_val_intCast (y (ix i))
  unfold polyToSpace
  have heq : (((x (ix i) : Word).val : ℤ)) = (((y (ix i) : Word).val : ℤ)) := by
    rw [hx, hy]; exact hi
  exact_mod_cast heq

theorem polyToSpace_diffMask (s : Setup stock) (t : Twiddles) (r : RowWords)
    (i : Fin 2048) (R : RingTape) (u v : Vector) :
    polyToSpace (diffMask (refTrial s t r u i) (refTrial s t r v i) R stock.n) =
      sample s t r i R v - sample s t r i R u := by
  funext j
  unfold polyToSpace
  apply Fin.ext
  have hrv : ((sample s t r i R v j).val : ℤ) =
      Layer.rearWord (extractCipher ((refTrial s t r v i).state R stock.n)) (rearAt j) := by
    unfold sample Smooth.suffix Layer.output Layer.rearWord; simp only [BitVec.val_toFin]
  have hru : ((sample s t r i R u j).val : ℤ) =
      Layer.rearWord (extractCipher ((refTrial s t r u i).state R stock.n)) (rearAt j) := by
    unfold sample Smooth.suffix Layer.output Layer.rearWord; simp only [BitVec.val_toFin]
  have he : ((sample s t r i R v j).val : ℤ) - ((sample s t r i R u j).val : ℤ) ≡
      diffMask (refTrial s t r u i) (refTrial s t r v i) R stock.n (ix j) [ZMOD 2 ^ 32] := by
    rw [hrv, hru]
    have hdiff := (extract_at ((refTrial s t r v i).state R stock.n) j).sub
      (extract_at ((refTrial s t r u i).state R stock.n) j)
    rw [neg_sub_neg] at hdiff
    exact hdiff
  have hsub : ((sample s t r i R v j - sample s t r i R u j).val : ℤ) ≡
      ((sample s t r i R v j).val : ℤ) - ((sample s t r i R u j).val : ℤ) [ZMOD 2 ^ 32] := by
    have h := word_sub_val_int (sample s t r i R v j) (sample s t r i R u j)
    unfold Int.ModEq; omega
  have h1 := hsub.trans he
  unfold Int.ModEq at h1
  have hcast := word_val_intCast (diffMask (refTrial s t r u i) (refTrial s t r v i) R stock.n (ix j))
  have hlt := (sample s t r i R v j - sample s t r i R u j).isLt
  have hmod : (((sample s t r i R v j - sample s t r i R u j).val : ℤ) % (2 ^ 32 : ℤ)) =
      ((sample s t r i R v j - sample s t r i R u j).val : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  have heq : (((diffMask (refTrial s t r u i) (refTrial s t r v i) R stock.n (ix j) : Word).val : ℤ)) =
      ((sample s t r i R v j - sample s t r i R u j).val : ℤ) := by
    rw [hcast, ← h1, hmod]
  exact_mod_cast heq

theorem testReal_G4 : TestReal G4Poly ((sym4WordBound : ℝ) ^ 394) where
  respects x y h := by unfold G4Poly; rw [polyToSpace_congr h]
  nonneg_val z := le_min zero_le_one (Finset.prod_nonneg fun _ _ => conv4Raw_nonneg _)
  le_one z := min_le_left _ _
  spread f hf := by
    refine scatter_real f hf G4Poly (fun w => ∏ i : Suffix, H4Word (w i)) _ ?_ ?_
    · intro z w hzw
      refine (min_le_right _ _).trans (Finset.prod_le_prod₀ (fun _ _ => conv4Raw_nonneg _) fun i _ => ?_)
      obtain ⟨δ, hδ, hmod⟩ := hzw i
      exact conv4Raw_le_H4Word (w i) (polyToSpace z i) δ hδ (hmod.trans ((polyToSpace_val_modEq z i).symm.add_right δ))
    · rw [expect_prod_pi (fun (_ : Suffix) (w : Word) => H4Word w),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, show switched stock = 394 by rfl,
          expect_H4Word_eq_sym4WordBound]
  nonneg := pow_nonneg (by rw [← expect_H4Word_eq_sym4WordBound]; exact Finset.expect_nonneg fun _ _ => H4Word_nonneg _) _

theorem testReal_G6 : TestReal G6Poly ((sym6WordBound : ℝ) ^ 394) where
  respects x y h := by unfold G6Poly; rw [polyToSpace_congr h]
  nonneg_val z := le_min zero_le_one (Finset.prod_nonneg fun _ _ => conv6Raw_nonneg _)
  le_one z := min_le_left _ _
  spread f hf := by
    refine scatter_real f hf G6Poly (fun w => ∏ i : Suffix, H6Word (w i)) _ ?_ ?_
    · intro z w hzw
      refine (min_le_right _ _).trans (Finset.prod_le_prod₀ (fun _ _ => conv6Raw_nonneg _) fun i _ => ?_)
      obtain ⟨δ, hδ, hmod⟩ := hzw i
      exact conv6Raw_le_H6Word (w i) (polyToSpace z i) δ hδ (hmod.trans ((polyToSpace_val_modEq z i).symm.add_right δ))
    · rw [expect_prod_pi (fun (_ : Suffix) (w : Word) => H6Word w),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, show switched stock = 394 by rfl,
          expect_H6Word_eq_sym6WordBound]
  nonneg := pow_nonneg (by rw [← expect_H6Word_eq_sym6WordBound]; exact Finset.expect_nonneg fun _ _ => H6Word_nonneg _) _

theorem testReal_G5 : TestReal G5Poly (Real.sqrt ((sym4WordBound : ℝ) ^ 394) * Real.sqrt ((sym6WordBound : ℝ) ^ 394)) where
  respects x y h := by unfold G5Poly; rw [polyToSpace_congr h]
  nonneg_val z := le_min zero_le_one (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  le_one z := min_le_left _ _
  spread f hf := by
    refine scatter_real f hf G5Poly (fun w => ∏ i : Suffix, Real.sqrt (H4Word (w i)) * Real.sqrt (H6Word (w i))) _ ?_ ?_
    · intro z w hzw
      refine (min_le_right _ _).trans (Finset.prod_le_prod₀
        (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun i _ => ?_)
      obtain ⟨δ, hδ, hmod⟩ := hzw i
      have h4 := conv4Raw_le_H4Word (w i) (polyToSpace z i) δ hδ (hmod.trans ((polyToSpace_val_modEq z i).symm.add_right δ))
      have h6 := conv6Raw_le_H6Word (w i) (polyToSpace z i) δ hδ (hmod.trans ((polyToSpace_val_modEq z i).symm.add_right δ))
      exact mul_le_mul (Real.sqrt_le_sqrt h4) (Real.sqrt_le_sqrt h6) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · rw [expect_prod_pi (fun (_ : Suffix) (w : Word) => Real.sqrt (H4Word w) * Real.sqrt (H6Word w)),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, show switched stock = 394 by rfl]
      have hcs : (𝔼 w : Word, Real.sqrt (H4Word w) * Real.sqrt (H6Word w)) ≤
          Real.sqrt (sym4WordBound : ℝ) * Real.sqrt (sym6WordBound : ℝ) := by
        rw [← expect_H4Word_eq_sym4WordBound, ← expect_H6Word_eq_sym6WordBound]
        simp only [Fintype.expect_eq_sum_div_card]
        have hcard : (0 : ℝ) < (Fintype.card Word : ℝ) := by exact_mod_cast Fintype.card_pos
        have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset Word)
          (fun w => Real.sqrt (H4Word w)) (fun w => Real.sqrt (H6Word w))
        simp_rw [Real.sq_sqrt (H4Word_nonneg _), Real.sq_sqrt (H6Word_nonneg _)] at h
        rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => H4Word_nonneg _),
            Real.sqrt_div (Finset.sum_nonneg fun _ _ => H6Word_nonneg _),
            div_mul_div_comm, Real.mul_self_sqrt hcard.le]
        exact div_le_div_of_nonneg_right h hcard.le
      refine (pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hcs 394).trans_eq ?_
      rw [mul_pow, sqrt_pow_eq (by rw [← expect_H4Word_eq_sym4WordBound]; exact Finset.expect_nonneg fun _ _ => H4Word_nonneg _),
          sqrt_pow_eq (by rw [← expect_H6Word_eq_sym6WordBound]; exact Finset.expect_nonneg fun _ _ => H6Word_nonneg _)]
  nonneg := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

def Fine4 {α : Type} [Fintype α] (F : RingTape → α → Space) : Prop :=
  (𝔼 R, 𝔼 a, 𝔼 b, areaK 4 (F R a) (F R b) 0) ≤ 1 / 2 ^ 3311

def Fine5 {α : Type} [Fintype α] (F : RingTape → α → Space) : Prop :=
  ∀ L : RingTape → α → α → Marks, (𝔼 R, 𝔼 a, 𝔼 b, areaK 5 (F R a) (F R b) (L R a b)) ≤ 1 / 2 ^ 3407

def Fine6 {α : Type} [Fintype α] (F : RingTape → α → Space) : Prop :=
  (𝔼 R, 𝔼 a, 𝔼 b, areaK 6 (F R a) (F R b) 0) ≤ 1 / 2 ^ 3504

theorem Fine4_sample (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) :
    Fine4 (sample s t r i) := by
  unfold Fine4
  rw [Exposure.reorder, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun v _ => ?_
  have hle : (𝔼 u, 𝔼 R, areaK 4 (sample s t r i R u) (sample s t r i R v) 0) ≤
      hitsReal s t r i (refTrial s t r v i) G4Poly stock.n := by
    refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
    unfold G4Poly
    rw [polyToSpace_diffMask s t r i R u v]
    exact area4_le_G4Space _ _
  refine hle.trans ((final_real s t r i (refTrial s t r v i) testReal_G4
    (fun _ => common_ref _ _ _ _ _ _ _)).trans ?_)
  have hcert : (((1 : ℚ) / 2 ^ 6930 + (2048 / 2047 : ℚ) * (sym4WordBound ^ 394 + (1 : ℚ) / 2 ^ 8169) : ℚ) : ℝ) ≤
      (((1 : ℚ) / 2 ^ 3311 : ℚ) : ℝ) := (Rat.cast_le (K := ℝ)).mpr cert_sym4_cost
  push_cast at hcert
  simpa only [AngleCount.cost] using hcert

theorem Fine6_sample (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) :
    Fine6 (sample s t r i) := by
  unfold Fine6
  rw [Exposure.reorder, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun v _ => ?_
  have hle : (𝔼 u, 𝔼 R, areaK 6 (sample s t r i R u) (sample s t r i R v) 0) ≤
      hitsReal s t r i (refTrial s t r v i) G6Poly stock.n := by
    refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
    unfold G6Poly
    rw [polyToSpace_diffMask s t r i R u v]
    exact area6_le_G6Space _ _
  refine hle.trans ((final_real s t r i (refTrial s t r v i) testReal_G6
    (fun _ => common_ref _ _ _ _ _ _ _)).trans ?_)
  have hcert : (((1 : ℚ) / 2 ^ 6930 + (2048 / 2047 : ℚ) * (sym6WordBound ^ 394 + (1 : ℚ) / 2 ^ 8169) : ℚ) : ℝ) ≤
      (((1 : ℚ) / 2 ^ 3504 : ℚ) : ℝ) := (Rat.cast_le (K := ℝ)).mpr cert_sym6_cost
  push_cast at hcert
  simpa only [AngleCount.cost] using hcert

theorem Fine5_sample (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) :
    Fine5 (sample s t r i) := by
  intro L
  rw [Exposure.reorder, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun v _ => ?_
  have hle : (𝔼 u, 𝔼 R, areaK 5 (sample s t r i R u) (sample s t r i R v) (L R u v)) ≤
      hitsReal s t r i (refTrial s t r v i) G5Poly stock.n := by
    refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
    unfold G5Poly
    rw [polyToSpace_diffMask s t r i R u v]
    exact area5_le_G5Space _ _ _
  refine hle.trans ((final_real s t r i (refTrial s t r v i) testReal_G5
    (fun _ => common_ref _ _ _ _ _ _ _)).trans ?_)
  have h4 : (sym4WordBound : ℝ) ^ 394 ≤ 1 / 2 ^ 3311 := by
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr cert_sym4
  have h6 : (sym6WordBound : ℝ) ^ 394 ≤ 1 / 2 ^ 3504 := by
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr cert_sym6
  have h5 : Real.sqrt ((sym4WordBound : ℝ) ^ 394) * Real.sqrt ((sym6WordBound : ℝ) ^ 394) ≤
      (2046 : ℝ) / (2048 * 2 ^ 3407) := by
    have hprod : (sym4WordBound : ℝ) ^ 394 * (sym6WordBound : ℝ) ^ 394 ≤ ((2046 : ℝ) / (2048 * 2 ^ 3407)) ^ 2 := by
      have h1 : (sym4WordBound : ℝ) ^ 394 * (sym6WordBound : ℝ) ^ 394 ≤ (1 / 2 ^ 3311 : ℝ) * (1 / 2 ^ 3504) :=
        mul_le_mul h4 h6 (pow_nonneg (by rw [← expect_H6Word_eq_sym6WordBound]; exact Finset.expect_nonneg fun _ _ => H6Word_nonneg _) _) (by positivity)
      refine h1.trans ?_
      rw [div_mul_div_comm, one_mul, ← pow_add, div_pow, mul_pow, ← pow_mul,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hnat : 2048 ^ 2 * 2 ^ (3407 * 2) ≤ 2046 ^ 2 * 2 ^ (3311 + 3504) := by
        rw [show 3311 + 3504 = 3407 * 2 + 1 by decide, pow_succ]
        have h2 : 2048 ^ 2 ≤ 2046 ^ 2 * 2 := by decide
        exact (Nat.mul_le_mul_right _ h2).trans_eq (by ring)
      exact_mod_cast hnat
    rw [← Real.sqrt_mul (pow_nonneg (by rw [← expect_H4Word_eq_sym4WordBound]; exact Finset.expect_nonneg fun _ _ => H4Word_nonneg _) _)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩
  unfold AngleCount.cost
  have h1 : (1 : ℝ) / 2 ^ 6930 ≤ 1 / (2 ^ 30 * 2 ^ 3407) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  have h2 : (1 : ℝ) / 2 ^ 8169 ≤ 1 / (2 ^ 30 * 2 ^ 3407) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  have h3 : (1 : ℝ) / (2 ^ 30 * 2 ^ 3407) + (2048 / 2047 : ℝ) *
      ((2046 : ℝ) / (2048 * 2 ^ 3407) + 1 / (2 ^ 30 * 2 ^ 3407)) ≤ 1 / 2 ^ 3407 := by
    have hnum : (1 : ℝ) / 2 ^ 30 + (2048 / 2047 : ℝ) * ((2046 : ℝ) / 2048 + 1 / 2 ^ 30) ≤ 1 := by norm_num
    have heq : (1 : ℝ) / (2 ^ 30 * 2 ^ 3407) + (2048 / 2047 : ℝ) *
        ((2046 : ℝ) / (2048 * 2 ^ 3407) + 1 / (2 ^ 30 * 2 ^ 3407)) =
        ((1 : ℝ) / 2 ^ 30 + (2048 / 2047 : ℝ) * ((2046 : ℝ) / 2048 + 1 / 2 ^ 30)) / 2 ^ 3407 := by ring
    rw [heq]; exact div_le_div_of_nonneg_right hnum (by positivity)
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left (add_le_add h5 h2) (by norm_num))).trans h3

theorem Fine4_id : Fine4 (fun _ => (id : Space → Space)) := by
  refine Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  have hle : (𝔼 z : Space, areaK 4 x z 0) ≤ 𝔼 z : Space, ∏ i : Suffix, H4Word (z i - x i) := by
    refine Finset.expect_le_expect fun z _ => (area4_le_G4Space x z).trans ((min_le_right _ _).trans ?_)
    exact Finset.prod_le_prod₀ (fun _ _ => conv4Raw_nonneg _) fun i _ =>
      conv4Raw_le_H4Word (z i - x i) (z i - x i) 0 (by decide) (by simp)
  refine hle.trans ?_
  rw [Fintype.expect_equiv (Equiv.addRight (-x))
    (fun z : Space => ∏ i : Suffix, H4Word (z i - x i))
    (fun Δ : Space => ∏ i : Suffix, H4Word (Δ i))
    (fun z => by simp [sub_eq_add_neg]),
    expect_prod_pi (fun (_ : Suffix) (w : Word) => H4Word w),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, show switched stock = 394 by rfl,
    expect_H4Word_eq_sym4WordBound]
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr cert_sym4

theorem Fine6_id : Fine6 (fun _ => (id : Space → Space)) := by
  refine Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  have hle : (𝔼 z : Space, areaK 6 x z 0) ≤ 𝔼 z : Space, ∏ i : Suffix, H6Word (z i - x i) := by
    refine Finset.expect_le_expect fun z _ => (area6_le_G6Space x z).trans ((min_le_right _ _).trans ?_)
    exact Finset.prod_le_prod₀ (fun _ _ => conv6Raw_nonneg _) fun i _ =>
      conv6Raw_le_H6Word (z i - x i) (z i - x i) 0 (by decide) (by simp)
  refine hle.trans ?_
  rw [Fintype.expect_equiv (Equiv.addRight (-x))
    (fun z : Space => ∏ i : Suffix, H6Word (z i - x i))
    (fun Δ : Space => ∏ i : Suffix, H6Word (Δ i))
    (fun z => by simp [sub_eq_add_neg]),
    expect_prod_pi (fun (_ : Suffix) (w : Word) => H6Word w),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, show switched stock = 394 by rfl,
    expect_H6Word_eq_sym6WordBound]
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr cert_sym6

theorem Fine5_id : Fine5 (fun _ => (id : Space → Space)) := by
  intro L
  refine Finset.expect_le Finset.univ_nonempty fun R _ =>
    Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  have hle : (𝔼 z : Space, areaK 5 x z (L R x z)) ≤
      𝔼 z : Space, ∏ i : Suffix, Real.sqrt (H4Word (z i - x i)) * Real.sqrt (H6Word (z i - x i)) := by
    refine Finset.expect_le_expect fun z _ => (area5_le_G5Space x z (L R x z)).trans ((min_le_right _ _).trans ?_)
    refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun i _ => ?_
    exact mul_le_mul
      (Real.sqrt_le_sqrt (conv4Raw_le_H4Word _ _ 0 (by decide) (by simp)))
      (Real.sqrt_le_sqrt (conv6Raw_le_H6Word _ _ 0 (by decide) (by simp)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine hle.trans ?_
  rw [Fintype.expect_equiv (Equiv.addRight (-x))
    (fun z : Space => ∏ i : Suffix, Real.sqrt (H4Word (z i - x i)) * Real.sqrt (H6Word (z i - x i)))
    (fun Δ : Space => ∏ i : Suffix, Real.sqrt (H4Word (Δ i)) * Real.sqrt (H6Word (Δ i)))
    (fun z => by simp [sub_eq_add_neg]),
    expect_prod_pi (fun (_ : Suffix) (w : Word) => Real.sqrt (H4Word w) * Real.sqrt (H6Word w)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, show switched stock = 394 by rfl]
  have hcs : (𝔼 w : Word, Real.sqrt (H4Word w) * Real.sqrt (H6Word w)) ≤
      Real.sqrt (sym4WordBound : ℝ) * Real.sqrt (sym6WordBound : ℝ) := by
    rw [← expect_H4Word_eq_sym4WordBound, ← expect_H6Word_eq_sym6WordBound]
    simp only [Fintype.expect_eq_sum_div_card]
    have hcard : (0 : ℝ) < (Fintype.card Word : ℝ) := by exact_mod_cast Fintype.card_pos
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset Word)
      (fun w => Real.sqrt (H4Word w)) (fun w => Real.sqrt (H6Word w))
    simp_rw [Real.sq_sqrt (H4Word_nonneg _), Real.sq_sqrt (H6Word_nonneg _)] at h
    rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => H4Word_nonneg _),
        Real.sqrt_div (Finset.sum_nonneg fun _ _ => H6Word_nonneg _),
        div_mul_div_comm, Real.mul_self_sqrt hcard.le]
    exact div_le_div_of_nonneg_right h hcard.le
  refine (pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hcs 394).trans ?_
  rw [mul_pow,
      sqrt_pow_eq (by rw [← expect_H4Word_eq_sym4WordBound]; exact Finset.expect_nonneg fun _ _ => H4Word_nonneg _),
      sqrt_pow_eq (by rw [← expect_H6Word_eq_sym6WordBound]; exact Finset.expect_nonneg fun _ _ => H6Word_nonneg _),
      ← Real.sqrt_mul (pow_nonneg (by rw [← expect_H4Word_eq_sym4WordBound]; exact Finset.expect_nonneg fun _ _ => H4Word_nonneg _) _)]
  have h4 : (sym4WordBound : ℝ) ^ 394 ≤ 1 / 2 ^ 3311 := by
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr cert_sym4
  have h6 : (sym6WordBound : ℝ) ^ 394 ≤ 1 / 2 ^ 3504 := by
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr cert_sym6
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (sym4WordBound : ℝ) ^ 394 * (sym6WordBound : ℝ) ^ 394 ≤ (1 / 2 ^ 3311 : ℝ) * (1 / 2 ^ 3504) :=
    mul_le_mul h4 h6 (pow_nonneg (by rw [← expect_H6Word_eq_sym6WordBound]; exact Finset.expect_nonneg fun _ _ => H6Word_nonneg _) _) (by positivity)
  refine h1.trans ?_
  rw [div_mul_div_comm, one_mul, ← pow_add, div_pow, one_pow, ← pow_mul,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
