module
public import FormalProof4FHE.TFHE.PBSFringeWideFourier
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure

/-!
# Kernel-checked Legendre-Fenchel certificates for Cases 1, 2, 3, 4, and `r = 3`

Uses water-filling duality (`sum_le_waterfill`) to certify exact top-`2^k`
averages with zero sorting proofs, plus integer-scaled `decide +kernel`
certificates for:
- Cases 1 & 2 (`r = 0+L`, `r = 1`): 1-digit `digTag` at `β = 3/4` (`≤ 1`).
- Case 3 (`r = 1+L`): 2+2+2+1 worst-case `4×4` transfer matrix at `β = 4/5` (`≤ (11/10)^3`).
- `r = 3` (no loop): 2+2+2+1 worst-case `4×4` transfer matrix at `β = 4/5` (`≤ (127/100)^3`).
- Case 4 (`r = 2`, no loop): `3+4` `(A0*B0 + A1*B1)` transfer matrix at `β = 27/32`,
  `W = 22272` (`w = 87/1024`), `K = 16` bins (`E_psi ≤ 223/100`).
-/

/-! ## Section 1: Water-filling duality and finite `lfFactor` certification -/

theorem sum_le_waterfill {ι : Type*} [Fintype ι] (f : ι → ℕ) (S : Finset ι) (τ : ℕ) :
    ∑ x ∈ S, f x ≤ S.card * τ + ∑ x : ι, (f x - τ) := by
  calc ∑ x ∈ S, f x ≤ ∑ x ∈ S, (τ + (f x - τ)) :=
        Finset.sum_le_sum fun x _ => by omega
    _ = S.card * τ + ∑ x ∈ S, (f x - τ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ S.card * τ + ∑ x : ι, (f x - τ) :=
        Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) _

/-- Water-filling upper bound on the top-`m` sum of `vals` using threshold `τ`. -/
def wfSumList (vals : List ℕ) (m τ : ℕ) : ℕ :=
  m * τ + vals.foldl (fun acc v => acc + (v - τ)) 0

theorem wfSumList_eq {n : ℕ} (f : Fin n → ℕ) (m τ : ℕ) :
    wfSumList ((List.finRange n).map f) m τ = m * τ + ∑ i : Fin n, (f i - τ) := by
  unfold wfSumList
  have hfold : ∀ (l : List (Fin n)) (init : ℕ),
      (l.map f).foldl (fun acc v => acc + (v - τ)) init = init + (l.map (fun i => f i - τ)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, List.sum_cons, ih]
      omega
  rw [hfold, zero_add, Fin.sum_univ_def]

/-- Zero-sort ceiling of `lfFactor (bnum/bden)` in fixed-point units of `1/scale` for `f / denom`,
using water-filling thresholds `taus` (one `τ` per `k ∈ 0..d`). -/
def lfCertList (d : ℕ) (vals : List ℕ) (taus : List ℕ) (denom bnum bden scale : ℕ) : ℕ :=
  (List.range (d + 1)).foldl (fun best k =>
    let m := 2 ^ k
    let τ := taus.getD k 0
    let wf := wfSumList vals m τ
    let num := wf * scale * bden ^ k
    let den := denom * (2 * bnum) ^ k
    let val := (num + den - 1) / den
    max best val) 0

def lfCertNat (d : ℕ) (f : Fin (2 ^ d) → ℕ) (taus : List ℕ) (denom bnum bden scale : ℕ) : ℕ :=
  lfCertList d ((List.finRange (2 ^ d)).map f) taus denom bnum bden scale

theorem foldl_max_ge {α : Type*} (l : List α) (g : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun best x => max best (g x)) init ∧
    ∀ x ∈ l, g x ≤ l.foldl (fun best x => max best (g x)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have h := ih (max init (g a))
    refine ⟨(le_max_left _ _).trans h.1, ?_⟩
    intro x hx
    rcases hx with rfl | hxt
    · exact (le_max_right _ _).trans h.1
    · exact h.2 x hxt

/-- Bijection between `Fin (2 ^ d)` and `Fin d → ZMod 2` via binary expansion. -/
def bitsOfFin (d : ℕ) (n : Fin (2 ^ d)) : Fin d → ZMod 2 :=
  fun i => ((n.val / 2 ^ i.val) % 2 : ℕ)

def finOfBits (d : ℕ) (v : Fin d → ZMod 2) : Fin (2 ^ d) :=
  ⟨∑ i : Fin d, (v i).val * 2 ^ i.val, by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      have h1 := ih (fun i => v i.castSucc)
      have h2 : (v (Fin.last d)).val < 2 := (v (Fin.last d)).isLt
      simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
      have h3 : (v (Fin.last d)).val * 2 ^ d ≤ 1 * 2 ^ d :=
        Nat.mul_le_mul_right (2 ^ d) (by omega)
      omega⟩

private theorem div_two_pow_sum_bits (d : ℕ) (v : Fin d → ZMod 2) (j : Fin d) :
    ((∑ i : Fin d, (v i).val * 2 ^ i.val) / 2 ^ j.val) % 2 = (v j).val := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hj : j.val < d
    · let j' : Fin d := ⟨j.val, hj⟩
      have hpow : 2 ^ d = 2 ^ j.val * 2 ^ (d - j.val) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj)]
      have h2 : 2 ∣ 2 ^ (d - j.val) := dvd_pow_self 2 (by omega)
      have hmul : (v (Fin.last d)).val * 2 ^ d = 2 ^ j.val * ((v (Fin.last d)).val * 2 ^ (d - j.val)) := by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
      have hmod : ((∑ i : Fin d, (v i.castSucc).val * 2 ^ i.val) / 2 ^ j.val +
          (v (Fin.last d)).val * 2 ^ (d - j.val)) % 2 =
          ((∑ i : Fin d, (v i.castSucc).val * 2 ^ i.val) / 2 ^ j.val) % 2 := by
        rcases h2 with ⟨k, hk⟩
        rw [hk, show (v (Fin.last d)).val * (2 * k) = 2 * ((v (Fin.last d)).val * k) by ring,
          Nat.add_mul_mod_self_left]
      rw [hmod]
      exact ih (fun i => v i.castSucc) j'
    · have hj_eq : j = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hj_eq
      simp only [Fin.val_last]
      have hlt : ∑ i : Fin d, (v i.castSucc).val * 2 ^ i.val < 2 ^ d := (finOfBits d (fun i => v i.castSucc)).isLt
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (v (Fin.last d)).isLt

theorem bitsOfFin_bijective (d : ℕ) : Function.Bijective (bitsOfFin d) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
  · intro v
    refine ⟨finOfBits d v, ?_⟩
    funext j
    unfold bitsOfFin finOfBits
    dsimp only
    rw [div_two_pow_sum_bits d v j]
    exact ZMod.natCast_zmod_val (v j)
  · simp [ZMod.card]

def bitsEquiv (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → ZMod 2) :=
  Equiv.ofBijective (bitsOfFin d) (bitsOfFin_bijective d)

/-- Master bridge: if `h (bitsEquiv d n) ≤ f n / denom` for all `n`, then for any threshold list `taus`,
`lfFactor (bnum/bden) h ≤ lfCertNat d f taus denom bnum bden scale / scale`. -/
theorem lfFactor_le_lfCertNat {d : ℕ} (h : (Fin d → ZMod 2) → ℝ) (f : Fin (2 ^ d) → ℕ)
    (taus : List ℕ) {denom bnum bden scale : ℕ} (hden : 0 < denom) (hbnum : 0 < bnum)
    (hbden : 0 < bden) (hscale : 0 < scale)
    (hbound : ∀ n : Fin (2 ^ d), h (bitsEquiv d n) ≤ (f n : ℝ) / (denom : ℝ)) :
    lfFactor ((bnum : ℝ) / (bden : ℝ)) h ≤
      (lfCertNat d f taus denom bnum bden scale : ℝ) / (scale : ℝ) := by
  unfold lfFactor
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hk_le : k ≤ d := by
    rw [Finset.mem_range, Fintype.card_fin] at hk
    omega
  have hBpos : (0 : ℝ) < (bnum : ℝ) / (bden : ℝ) := by positivity
  rw [div_le_iff₀ (pow_pos hBpos k)]
  refine topAvg_le h k (by positivity) fun S hS => ?_
  let S' : Finset (Fin (2 ^ d)) := S.preimage (bitsEquiv d) (fun x _ y _ hxy => (bitsEquiv d).injective hxy)
  have himg : S'.image (bitsEquiv d) = S := by
    ext x
    simp only [Finset.mem_image, S']
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ Finset.mem_preimage.mp ha,
      fun hx => ⟨(bitsEquiv d).symm x, Finset.mem_preimage.mpr (by simpa using hx),
        (bitsEquiv d).apply_symm_apply x⟩⟩
  have hS'_card : S'.card = 2 ^ k := by
    rw [← hS, ← himg, Finset.card_image_of_injective _ (bitsEquiv d).injective]
  have hsum_le : ∑ x ∈ S, h x ≤ (∑ n ∈ S', (f n : ℝ)) / (denom : ℝ) := by
    rw [← himg, Finset.sum_image (fun x _ y _ hxy => (bitsEquiv d).injective hxy), Finset.sum_div]
    exact Finset.sum_le_sum fun n _ => hbound n
  let vals := (List.finRange (2 ^ d)).map f
  let τ := taus.getD k 0
  have hwf : ∑ n ∈ S', f n ≤ wfSumList vals (2 ^ k) τ := by
    rw [wfSumList_eq, ← hS'_card]
    exact sum_le_waterfill f S' τ
  have hcert_k :
      ((wfSumList vals (2 ^ k) τ * scale * bden ^ k + denom * (2 * bnum) ^ k - 1) /
        (denom * (2 * bnum) ^ k)) ≤ lfCertNat d f taus denom bnum bden scale := by
    have hmem : k ∈ List.range (d + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    exact (foldl_max_ge (List.range (d + 1)) (fun j =>
      let m := 2 ^ j
      let τj := taus.getD j 0
      let wf := wfSumList vals m τj
      let num := wf * scale * bden ^ j
      let den := denom * (2 * bnum) ^ j
      (num + den - 1) / den) 0).2 k hmem
  have hden_pos : 0 < denom * (2 * bnum) ^ k := by positivity
  have hnat_ineq : wfSumList vals (2 ^ k) τ * scale * bden ^ k ≤
      lfCertNat d f taus denom bnum bden scale * (denom * (2 * bnum) ^ k) := by
    set N := wfSumList vals (2 ^ k) τ * scale * bden ^ k
    set D := denom * (2 * bnum) ^ k
    have hdiv : N ≤ ((N + D - 1) / D) * D := by
      have h1 := Nat.div_add_mod (N + D - 1) D
      have h2 := Nat.mod_lt (N + D - 1) hden_pos
      have h3 : D * ((N + D - 1) / D) = ((N + D - 1) / D) * D := Nat.mul_comm _ _
      omega
    exact hdiv.trans (Nat.mul_le_mul_right D hcert_k)
  have hreal_ineq : (wfSumList vals (2 ^ k) τ : ℝ) * (scale : ℝ) * (bden : ℝ) ^ k ≤
      (lfCertNat d f taus denom bnum bden scale : ℝ) * ((denom : ℝ) * (2 * (bnum : ℝ)) ^ k) := by
    exact_mod_cast hnat_ineq
  have hsum_real : ∑ x ∈ S, h x ≤ (wfSumList vals (2 ^ k) τ : ℝ) / (denom : ℝ) := by
    refine hsum_le.trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hwf) (by positivity)
  calc (∑ x ∈ S, h x) / (2 ^ k : ℝ)
      ≤ ((wfSumList vals (2 ^ k) τ : ℝ) / (denom : ℝ)) / (2 ^ k : ℝ) :=
        div_le_div_of_nonneg_right hsum_real (by positivity)
    _ ≤ (lfCertNat d f taus denom bnum bden scale : ℝ) / (scale : ℝ) * ((bnum : ℝ) / (bden : ℝ)) ^ k := by
        rw [div_div, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : (2 : ℝ) ^ k * (bnum : ℝ) ^ k = (2 * (bnum : ℝ)) ^ k := (mul_pow 2 (bnum : ℝ) k).symm
        calc (wfSumList vals (2 ^ k) τ : ℝ) * ((scale : ℝ) * (bden : ℝ) ^ k)
            = (wfSumList vals (2 ^ k) τ : ℝ) * (scale : ℝ) * (bden : ℝ) ^ k := by ring
          _ ≤ (lfCertNat d f taus denom bnum bden scale : ℝ) * ((denom : ℝ) * (2 * (bnum : ℝ)) ^ k) := hreal_ineq
          _ = (lfCertNat d f taus denom bnum bden scale : ℝ) * (bnum : ℝ) ^ k * ((denom : ℝ) * (2 : ℝ) ^ k) := by
              rw [← hpow]; ring

/-! ## Section 2: Digit-level integer transfer matrices -/

/-- Integer tag of a base-4 digit `d ∈ {0,1,2,3}` packed as `b0 + 2*b1 ∈ {0,1,2}`. -/
def digTagNat (d : ℕ) : ℕ :=
  (d % 2) + 2 * (if d % 4 = 0 then 1 else 0)

/-- Sign `(-1)^{⟨xi, z⟩}` for 2-bit packed `xi, z ∈ {0..3}` as `ℤ ∈ {-1, 1}`. -/
def sign2 (xi z : ℕ) : ℤ :=
  if ((xi % 2) * (z % 2) + ((xi / 2) % 2) * ((z / 2) % 2)) % 2 = 0 then 1 else -1

/-- Single-digit `digTag` Walsh sum (scaled by 4): `∑_{u=0}^3 (-1)^{⟨xi, tag(u)⟩}`. -/
def hat1Int (xi : Fin 4) : ℤ :=
  (List.range 4).foldl (fun acc u => acc + sign2 xi.val (digTagNat u)) 0

def taus2 : List ℕ := [4, 2, 0]
def taus4 : List ℕ := [16, 12, 8, 4, 0]

theorem cert_case12 :
    lfCertNat 2 (fun xi => (hat1Int xi).natAbs) taus2 4 3 4 100 ≤ 100 := by
  decide +kernel

/-- Single-digit `2×2` transfer matrix for `tag(u) ⊕ tag(u + dr + cin)` (scaled by 4). -/
def T2Int (dr xir cin cout : ℕ) : ℤ :=
  (List.range 4).foldl (fun acc u =>
    let s := u + dr + cin
    if s / 4 = cout then
      acc + sign2 xir (digTagNat u ^^^ digTagNat (s % 4))
    else acc) 0

/-- Fast `O(1)` lookup table for `T2Int dr xir`, returning `(t00, t01, t10, t11)`. -/
def t2Mat (dr xir : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  match dr, xir with
  | 0, 0 => (4, 0, 3, 1)
  | 0, 1 => (4, 0, -3, -1)
  | 0, 2 => (4, 0, 1, -1)
  | 0, 3 => (4, 0, -1, 1)
  | 1, 0 => (3, 1, 2, 2)
  | 1, 1 => (-3, -1, 2, 2)
  | 1, 2 => (1, -1, 0, 0)
  | 1, 3 => (-1, 1, 0, 0)
  | 2, 0 => (2, 2, 1, 3)
  | 2, 1 => (2, 2, -1, -3)
  | 2, 2 => (0, 0, -1, 1)
  | 2, 3 => (0, 0, 1, -1)
  | 3, 0 => (1, 3, 0, 4)
  | 3, 1 => (-1, -3, 0, 4)
  | 3, 2 => (-1, 1, 0, 4)
  | 3, 3 => (1, -1, 0, 4)
  | _, _ => (0, 0, 0, 0)

theorem t2Mat_eq :
    (List.range 4).all (fun dr =>
      (List.range 4).all (fun xir =>
        let m := t2Mat dr xir
        decide (m.1 = T2Int dr xir 0 0 ∧ m.2.1 = T2Int dr xir 0 1 ∧
                m.2.2.1 = T2Int dr xir 1 0 ∧ m.2.2.2 = T2Int dr xir 1 1))) = true := by
  decide +kernel

/-- Single-digit `4×4` transfer matrix for Case 3: `tag(u + yr + c1) ⊕ tag(2u + c2)` (scaled by 4). -/
def M3Int (yr xir s1 s2 : ℕ) : ℤ :=
  let c1 := s1 / 2
  let c2 := s1 % 2
  (List.range 4).foldl (fun acc u =>
    let v1 := u + yr + c1
    let v2 := 2 * u + c2
    if (v1 / 4) * 2 + (v2 / 4) = s2 then
      acc + sign2 xir (digTagNat (v1 % 4) ^^^ digTagNat (v2 % 4))
    else acc) 0

/-- Single-digit `4×4` transfer matrix for `r = 3` (no loop): `tag(u) ⊕ tag(u+d1+c1) ⊕ tag(u+d2+c2)` (scaled by 4). -/
def Mr3Int (d1 d2 xir s1 s2 : ℕ) : ℤ :=
  let c1 := s1 / 2
  let c2 := s1 % 2
  (List.range 4).foldl (fun acc u =>
    let v1 := u + d1 + c1
    let v2 := u + d2 + c2
    if (v1 / 4) * 2 + (v2 / 4) = s2 then
      acc + sign2 xir (digTagNat u ^^^ digTagNat (v1 % 4) ^^^ digTagNat (v2 % 4))
    else acc) 0

/-! ## Section 3: Kernel certificates for Case 3 (`r = 1 + loop`) and `r = 3` (no loop) -/

/-- Case 3 rightmost 1-digit check (`β = 4/5`, scale `100`): every `(yr, s1)` has `lf ≤ 1`. -/
def case3EndOk : Bool :=
  (List.range 4).all fun yr =>
    (List.range 4).all fun s1 =>
      lfCertNat 2 (fun xi =>
        (((List.range 4).foldl (fun acc s2 => acc + M3Int yr xi.val s1 s2) 0).natAbs)) taus2 4 4 5 100 ≤ 100

theorem cert_case3_end : case3EndOk = true := by
  decide +kernel

/-- Flat `4×4` tuple matrix (`O(1)` projections, zero `List.getD`). -/
abbrev Row4 := ℤ × ℤ × ℤ × ℤ
abbrev Mat4 := Row4 × Row4 × Row4 × Row4

def mkMat4 (f : ℕ → ℕ → ℤ) : Mat4 :=
  ((f 0 0, f 0 1, f 0 2, f 0 3),
   (f 1 0, f 1 1, f 1 2, f 1 3),
   (f 2 0, f 2 1, f 2 2, f 2 3),
   (f 3 0, f 3 1, f 3 2, f 3 3))

def rowOfMat4 (m : Mat4) (s : ℕ) : Row4 :=
  match s with
  | 0 => m.1
  | 1 => m.2.1
  | 2 => m.2.2.1
  | _ => m.2.2.2

def rowSumAbsMul4 (r : Row4) (m : Mat4) : ℕ :=
  let (a0, a1, a2, a3) := r
  let ((b00, b01, b02, b03), (b10, b11, b12, b13), (b20, b21, b22, b23), (b30, b31, b32, b33)) := m
  (a0 * b00 + a1 * b10 + a2 * b20 + a3 * b30).natAbs +
  (a0 * b01 + a1 * b11 + a2 * b21 + a3 * b31).natAbs +
  (a0 * b02 + a1 * b12 + a2 * b22 + a3 * b32).natAbs +
  (a0 * b03 + a1 * b13 + a2 * b23 + a3 * b33).natAbs

/-- Case 3 2-digit step row-sum of `|M2|` (scaled by 16): `∑_{s3} |∑_{s2} M(y0,x0)_{s1,s2} M(y1,x1)_{s2,s3}|`. -/
def case3StepVal (y0 y1 s1 : ℕ) (xi : Fin 16) : ℕ :=
  let x0 := xi.val % 4
  let x1 := xi.val / 4
  (List.range 4).foldl (fun acc s3 =>
    let entry := (List.range 4).foldl (fun e s2 => e + M3Int y0 x0 s1 s2 * M3Int y1 x1 s2 s3) 0
    acc + entry.natAbs) 0

def case3StepOk : Bool :=
  let m3 : List (List Mat4) :=
    (List.range 4).map fun y => (List.range 4).map fun x => mkMat4 (M3Int y x)
  m3.all fun mA =>
    m3.all fun mB =>
      (List.range 4).all fun s1 =>
        let vals := mB.flatMap fun matB =>
          mA.map fun matA => rowSumAbsMul4 (rowOfMat4 matA s1) matB
        lfCertList 4 vals taus4 16 4 5 100 ≤ 120

theorem cert_case3_step : case3StepOk = true := by
  decide +kernel

/-- `r = 3` (no loop) rightmost 1-digit check (`β = 4/5`, scale `100`): every `(d1, d2, s1)` has `lf ≤ 1`. -/
def r3EndOk : Bool :=
  (List.range 4).all fun d1 =>
    (List.range 4).all fun d2 =>
      (List.range 4).all fun s1 =>
        lfCertNat 2 (fun xi =>
          (((List.range 4).foldl (fun acc s2 => acc + Mr3Int d1 d2 xi.val s1 s2) 0).natAbs)) taus2 4 4 5 100 ≤ 100

theorem cert_r3_end : r3EndOk = true := by
  decide +kernel

/-- `r = 3` (no loop) 2-digit step row-sum of `|M2|` (scaled by 16). -/
def r3StepVal (a0 a1 b0 b1 s1 : ℕ) (xi : Fin 16) : ℕ :=
  let x0 := xi.val % 4
  let x1 := xi.val / 4
  (List.range 4).foldl (fun acc s3 =>
    let entry := (List.range 4).foldl (fun e s2 => e + Mr3Int a0 b0 x0 s1 s2 * Mr3Int a1 b1 x1 s2 s3) 0
    acc + entry.natAbs) 0

def r3StepOk : Bool :=
  let mr3 : List (List Mat4) :=
    (List.range 16).map fun ab =>
      let a := ab % 4; let b := ab / 4
      (List.range 4).map fun x => mkMat4 (Mr3Int a b x)
  mr3.all fun mA =>
    mr3.all fun mB =>
      (List.range 4).all fun s1 =>
        let vals := mB.flatMap fun matB =>
          mA.map fun matA => rowSumAbsMul4 (rowOfMat4 matA s1) matB
        lfCertList 4 vals taus4 16 4 5 100 ≤ 135

theorem cert_r3_step : r3StepOk = true := by
  decide +kernel

/-! ## Section 4: Seamless `L^4` (`Sym^4`) kernel certificate for Case 4 (`β = 2^{-1/4}`, `W = 22272`) -/

/-- Exact `3×3` `Sym^4` transition on even coordinates `(v0, v2, v4)` (scaled by `64`;
odd rows `1, 3` of `Sym^4(T2(d))` vanish identically for all `d ∈ {0..3}`). -/
def s4Step (d : ℕ) (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a, b, c) := v
  match d with
  | 0 => (256 * a, 80 * a + 16 * b, 41 * a + 30 * b + c)
  | 1 => (41 * a + 30 * b + c, 18 * a + 44 * b + 2 * c, 8 * a + 48 * b + 8 * c)
  | 2 => (8 * a + 48 * b + 8 * c, 2 * a + 44 * b + 18 * c, a + 30 * b + 41 * c)
  | _ => (a + 30 * b + 41 * c, 16 * b + 80 * c, 256 * c)

/-- Exact `r = 6` initial vector `Sym^4(T2(d6)) * (1, 1, 1, 1, 1)` on `(v0, v2, v4)` (scaled by `64`). -/
def s4Init (d : ℕ) : ℕ × ℕ × ℕ :=
  match d with
  | 0 => (256, 128, 128)
  | 1 => (128, 128, 128)
  | 2 => (128, 128, 128)
  | _ => (128, 128, 256)

/-- Exact `Sym^4` vector for any `q ∈ Fin 16384` (scaled by `64^7 = 2^42`). -/
def s4VecOf (q : ℕ) : ℕ × ℕ × ℕ :=
  let v6 := s4Init ((q / 4096) % 4)
  let v5 := s4Step ((q / 1024) % 4) v6
  let v4 := s4Step ((q / 256) % 4) v5
  let v3 := s4Step ((q / 64) % 4) v4
  let v2 := s4Step ((q / 16) % 4) v3
  let v1 := s4Step ((q / 4) % 4) v2
  s4Step (q % 4) v1

/-- Fast verified integer 4th-root ceiling (`x ≤ (ceilRoot4 x)^4`). -/
def newton4 (x r : ℕ) : ℕ :=
  (3 * r + x / (r * r * r)) / 4 + 1

def guess4 (x : ℕ) : ℕ :=
  if x ≤ 33177600 then
    if x ≤ 6553600 then 50 else 76
  else if x ≤ 530841600 then
    if x ≤ 134217728 then 108 else 152
  else if x ≤ 8493465600 then
    if x ≤ 2147483648 then 216 else 304
  else if x ≤ 135895449600 then
    if x ≤ 34359738368 then 432 else 608
  else 900

def ceilRoot4 (x : ℕ) : ℕ :=
  let r1 := newton4 x (guess4 x)
  let r2 := newton4 x r1
  let r := if x ≤ (r2 - 1) * (r2 - 1) * (r2 - 1) * (r2 - 1) then r2 - 1 else r2
  if x ≤ r * r * r * r then r else x

theorem ceilRoot4_spec (x : ℕ) : x ≤ (ceilRoot4 x) ^ 4 := by
  unfold ceilRoot4
  dsimp only
  set r1 := newton4 x (guess4 x)
  set r2 := newton4 x r1
  set r := if x ≤ (r2 - 1) * (r2 - 1) * (r2 - 1) * (r2 - 1) then r2 - 1 else r2
  by_cases h : x ≤ r * r * r * r
  · simp only [h, ↓reduceIte]
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h
  · simp only [h, ↓reduceIte]
    cases x with
    | zero => simp
    | succ n =>
      have h1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h2 : (n + 1) ^ 1 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right h1 (by decide)
      simpa only [pow_one] using h2

/-- Even `u` weights `(a0^4, 6 a0^2 a1^2, a1^4)` at `p = pNum / 1024`, scaled by `2^40`,
with exact linear `a`-widening weights `a0 = 1 - p + w`, `a1 = p + w` (`w = 87/1024`). -/
def uVec (pNum : ℕ) : ℕ × ℕ × ℕ :=
  let a0 := 1111 - pNum
  let a1 := pNum + 87
  (a0 * a0 * a0 * a0, 6 * a0 * a0 * a1 * a1, a1 * a1 * a1 * a1)

def dot3 (u v : ℕ × ℕ × ℕ) : ℕ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def shift58 : ℕ := 288230376151711744

def evalBin (uLo uHi v : ℕ × ℕ × ℕ) : ℕ :=
  let x := max (dot3 uLo v) (dot3 uHi v)
  ceilRoot4 ((x + shift58 - 1) / shift58)

def u0sLo : ℕ × ℕ × ℕ := uVec 0
def u0sHi : ℕ × ℕ × ℕ := uVec 256
def u0pLo : ℕ × ℕ × ℕ := uVec 937
def u0pHi : ℕ × ℕ × ℕ := uVec 1024
def u1Lo : ℕ × ℕ × ℕ := uVec 169
def u1Hi : ℕ × ℕ × ℕ := uVec 512
def u2Lo : ℕ × ℕ × ℕ := uVec 425
def u2Hi : ℕ × ℕ × ℕ := uVec 768
def u3Lo : ℕ × ℕ × ℕ := uVec 681
def u3Hi : ℕ × ℕ × ℕ := uVec 1024

def leafScore (vPrev v : ℕ × ℕ × ℕ) : ℕ :=
  let x0 := max (max (dot3 u0sLo v) (dot3 u0sHi v)) (max (dot3 u0pLo vPrev) (dot3 u0pHi vPrev))
  let r0 := ceilRoot4 ((x0 + shift58 - 1) / shift58)
  r0 + evalBin u1Lo u1Hi v + evalBin u2Lo u2Hi v + evalBin u3Lo u3Hi v

def rightLeaf : ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)
  | 0, v => v
  | n + 1, v => rightLeaf n (s4Step 3 v)

def sumTree : ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℕ
  | 0, vPrev, v => leafScore vPrev v
  | n + 1, vPrev, v =>
    let v0 := s4Step 0 v
    let v1 := s4Step 1 v
    let v2 := s4Step 2 v
    let v3 := s4Step 3 v
    sumTree n vPrev v0 +
    sumTree n (rightLeaf n v0) v1 +
    sumTree n (rightLeaf n v1) v2 +
    sumTree n (rightLeaf n v2) v3

def totalCase4Sym4Aux (n : ℕ) : ℕ :=
  sumTree n (rightLeaf n (s4Init 3)) (s4Init 0) +
  sumTree n (rightLeaf n (s4Init 0)) (s4Init 1) +
  sumTree n (rightLeaf n (s4Init 1)) (s4Init 2) +
  sumTree n (rightLeaf n (s4Init 2)) (s4Init 3)

/-- Case 4 seamless `L^4` (`Sym^4`) kernel certificate at `β = 2^{-1/4}` (`K = 4`, scale `64`):
`E[X_wid^{1/4}] ≤ 235 / 100` (actual ≈ `2.3426`). -/
theorem cert_case4_sym4 : totalCase4Sym4Aux 6 * 100 ≤ 235 * (4 * 16384 * 64) := by
  decide +kernel

/-- Auxiliary: `sumTree` over `4^n` leaves equals the explicit `Finset.range (4^n)` sum. -/
private def s4StepPath : ℕ → ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)
  | 0, _, v => v
  | n + 1, idx, v => s4StepPath n (idx % 4 ^ n) (s4Step ((idx / 4 ^ n) % 4) v)

private theorem s4StepPath_rightLeaf (n : ℕ) (v : ℕ × ℕ × ℕ) :
    s4StepPath n (4 ^ n - 1) v = rightLeaf n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have hpow : 0 < 4 ^ n := Nat.pow_pos (by decide)
    have heq : 4 ^ (n + 1) - 1 = 4 ^ n * 3 + (4 ^ n - 1) := by rw [pow_succ]; omega
    have hdiv : (4 ^ (n + 1) - 1) / 4 ^ n = 3 := by
      rw [heq, Nat.mul_add_div hpow, Nat.div_eq_of_lt (by omega : 4 ^ n - 1 < 4 ^ n), add_zero]
    have hmod : (4 ^ (n + 1) - 1) % 4 ^ n = 4 ^ n - 1 := by
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 4 ^ n - 1 < 4 ^ n)]
    simp only [s4StepPath, rightLeaf, hdiv, hmod, show (3 : ℕ) % 4 = 3 by decide]
    exact ih (s4Step 3 v)

private theorem sumTree_eq_range (n : ℕ) (vPrev v : ℕ × ℕ × ℕ) :
    sumTree n vPrev v =
      ∑ k ∈ Finset.range (4 ^ n),
        leafScore (if k = 0 then vPrev else s4StepPath n (k - 1) v) (s4StepPath n k v) := by
  induction n generalizing vPrev v with
  | zero =>
    simp [sumTree, s4StepPath]
  | succ n ih =>
    have hpow : 0 < 4 ^ n := Nat.pow_pos (by decide)
    have hsplit : ∀ (f : ℕ → ℕ),
        ∑ k ∈ Finset.range (4 ^ (n + 1)), f k =
          (∑ k ∈ Finset.range (4 ^ n), f k) +
          (∑ k ∈ Finset.range (4 ^ n), f (4 ^ n + k)) +
          (∑ k ∈ Finset.range (4 ^ n), f (2 * 4 ^ n + k)) +
          (∑ k ∈ Finset.range (4 ^ n), f (3 * 4 ^ n + k)) := by
      intro f
      rw [show 4 ^ (n + 1) = 4 ^ n + 4 ^ n + 4 ^ n + 4 ^ n by rw [pow_succ]; omega]
      rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun k _ => by congr 1; omega
      · refine Finset.sum_congr rfl fun k _ => by congr 1; omega
    rw [hsplit]
    simp only [sumTree]
    have hstep (d k : ℕ) (hd : d < 4) (hk : k < 4 ^ n) :
        s4StepPath (n + 1) (d * 4 ^ n + k) v = s4StepPath n k (s4Step d v) := by
      have hdiv : (d * 4 ^ n + k) / 4 ^ n = d := by
        rw [Nat.mul_comm d, Nat.mul_add_div hpow, Nat.div_eq_of_lt hk, add_zero]
      have hmod : (d * 4 ^ n + k) % 4 ^ n = k := by
        rw [Nat.mul_comm d, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      simp only [s4StepPath, hdiv, hmod, Nat.mod_eq_of_lt hd]
    rw [ih vPrev (s4Step 0 v), ih (rightLeaf n (s4Step 0 v)) (s4Step 1 v),
        ih (rightLeaf n (s4Step 1 v)) (s4Step 2 v), ih (rightLeaf n (s4Step 2 v)) (s4Step 3 v)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkl : k < 4 ^ n := Finset.mem_range.mp hk
      have hcur : s4StepPath (n + 1) k v = s4StepPath n k (s4Step 0 v) := by
        simpa only [zero_mul, zero_add] using hstep 0 k (by decide) hkl
      by_cases hk0 : k = 0
      · subst hk0; simp [hcur]
      · have hprev : s4StepPath (n + 1) (k - 1) v = s4StepPath n (k - 1) (s4Step 0 v) := by
          simpa only [zero_mul, zero_add] using hstep 0 (k - 1) (by decide) (by omega)
        simp [hk0, hcur, hprev]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkl : k < 4 ^ n := Finset.mem_range.mp hk
      have hcur : s4StepPath (n + 1) (4 ^ n + k) v = s4StepPath n k (s4Step 1 v) := by
        simpa only [one_mul] using hstep 1 k (by decide) hkl
      by_cases hk0 : k = 0
      · subst hk0
        simp only [add_zero] at hcur
        have hprev : s4StepPath (n + 1) (4 ^ n - 1) v = rightLeaf n (s4Step 0 v) := by
          have h1 := hstep 0 (4 ^ n - 1) (by decide) (by omega)
          simp only [zero_mul, zero_add] at h1
          rw [h1, s4StepPath_rightLeaf]
        simp [hcur, hprev]
      · have hprev : s4StepPath (n + 1) (4 ^ n + k - 1) v = s4StepPath n (k - 1) (s4Step 1 v) := by
          rw [show 4 ^ n + k - 1 = 1 * 4 ^ n + (k - 1) by omega]
          exact hstep 1 (k - 1) (by decide) (by omega)
        simp [hk0, hcur, hprev]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkl : k < 4 ^ n := Finset.mem_range.mp hk
      have hcur : s4StepPath (n + 1) (2 * 4 ^ n + k) v = s4StepPath n k (s4Step 2 v) :=
        hstep 2 k (by decide) hkl
      by_cases hk0 : k = 0
      · subst hk0
        simp only [add_zero] at hcur
        have hprev : s4StepPath (n + 1) (2 * 4 ^ n - 1) v = rightLeaf n (s4Step 1 v) := by
          rw [show 2 * 4 ^ n - 1 = 1 * 4 ^ n + (4 ^ n - 1) by omega,
              hstep 1 (4 ^ n - 1) (by decide) (by omega), s4StepPath_rightLeaf]
        simp [hcur, hprev]
      · have hprev : s4StepPath (n + 1) (2 * 4 ^ n + k - 1) v = s4StepPath n (k - 1) (s4Step 2 v) := by
          rw [show 2 * 4 ^ n + k - 1 = 2 * 4 ^ n + (k - 1) by omega]
          exact hstep 2 (k - 1) (by decide) (by omega)
        simp [hk0, hcur, hprev]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkl : k < 4 ^ n := Finset.mem_range.mp hk
      have hcur : s4StepPath (n + 1) (3 * 4 ^ n + k) v = s4StepPath n k (s4Step 3 v) :=
        hstep 3 k (by decide) hkl
      by_cases hk0 : k = 0
      · subst hk0
        simp only [add_zero] at hcur
        have hprev : s4StepPath (n + 1) (3 * 4 ^ n - 1) v = rightLeaf n (s4Step 2 v) := by
          rw [show 3 * 4 ^ n - 1 = 2 * 4 ^ n + (4 ^ n - 1) by omega,
              hstep 2 (4 ^ n - 1) (by decide) (by omega), s4StepPath_rightLeaf]
        simp [hcur, hprev]
      · have hprev : s4StepPath (n + 1) (3 * 4 ^ n + k - 1) v = s4StepPath n (k - 1) (s4Step 3 v) := by
          rw [show 3 * 4 ^ n + k - 1 = 3 * 4 ^ n + (k - 1) by omega]
          exact hstep 3 (k - 1) (by decide) (by omega)
        simp [hk0, hcur, hprev]

private theorem s4StepPath6_eq (d k : ℕ) (hd : d < 4) (hk : k < 4096) :
    s4StepPath 6 k (s4Init d) = s4VecOf (d * 4096 + k) := by
  have h1024_256 : k % 1024 % 256 = k % 256 := Nat.mod_mod_of_dvd k (by decide)
  have h256_64 : k % 256 % 64 = k % 64 := Nat.mod_mod_of_dvd k (by decide)
  have h64_16 : k % 64 % 16 = k % 16 := Nat.mod_mod_of_dvd k (by decide)
  have h16_4 : k % 16 % 4 = k % 4 := Nat.mod_mod_of_dvd k (by decide)
  have h6 : (d * 4096 + k) / 4096 % 4 = d := by omega
  have h5 : (d * 4096 + k) / 1024 % 4 = k / 1024 % 4 := by omega
  have h4' : (d * 4096 + k) / 256 % 4 = k % 1024 / 256 % 4 := by omega
  have h3 : (d * 4096 + k) / 64 % 4 = k % 256 / 64 % 4 := by omega
  have h2 : (d * 4096 + k) / 16 % 4 = k % 64 / 16 % 4 := by omega
  have h1 : (d * 4096 + k) / 4 % 4 = k % 16 / 4 % 4 := by omega
  have h0 : (d * 4096 + k) % 4 = k % 4 := by omega
  have h0' : k % 4 % 4 = k % 4 := Nat.mod_mod _ _
  unfold s4VecOf
  simp only [s4StepPath, show (4 : ℕ) ^ 5 = 1024 by decide, show (4 : ℕ) ^ 4 = 256 by decide,
    show (4 : ℕ) ^ 3 = 64 by decide, show (4 : ℕ) ^ 2 = 16 by decide,
    show (4 : ℕ) ^ 1 = 4 by decide, show (4 : ℕ) ^ 0 = 1 by decide, Nat.div_one,
    h1024_256, h256_64, h64_16, h16_4, h0', h6, h5, h4', h3, h2, h1, h0]

private theorem totalCase4Sym4Aux_eq (n : ℕ) :
    totalCase4Sym4Aux n =
      (∑ k ∈ Finset.range (4 ^ n), leafScore (if k = 0 then rightLeaf n (s4Init 3) else s4StepPath n (k - 1) (s4Init 0)) (s4StepPath n k (s4Init 0))) +
      (∑ k ∈ Finset.range (4 ^ n), leafScore (if k = 0 then rightLeaf n (s4Init 0) else s4StepPath n (k - 1) (s4Init 1)) (s4StepPath n k (s4Init 1))) +
      (∑ k ∈ Finset.range (4 ^ n), leafScore (if k = 0 then rightLeaf n (s4Init 1) else s4StepPath n (k - 1) (s4Init 2)) (s4StepPath n k (s4Init 2))) +
      (∑ k ∈ Finset.range (4 ^ n), leafScore (if k = 0 then rightLeaf n (s4Init 2) else s4StepPath n (k - 1) (s4Init 3)) (s4StepPath n k (s4Init 3))) := by
  unfold totalCase4Sym4Aux
  rw [sumTree_eq_range, sumTree_eq_range, sumTree_eq_range, sumTree_eq_range]

theorem totalCase4Sym4_eq_sum :
    totalCase4Sym4Aux 6 = ∑ q : Fin 16384, leafScore (s4VecOf ((q.val + 16383) % 16384)) (s4VecOf q.val) := by
  have hlast3 : rightLeaf 6 (s4Init 3) = s4VecOf 16383 := by
    rw [← s4StepPath_rightLeaf 6 (s4Init 3), show 4 ^ 6 - 1 = 4095 by decide]
    exact s4StepPath6_eq 3 4095 (by decide) (by decide)
  have hlast0 : rightLeaf 6 (s4Init 0) = s4VecOf 4095 := by
    rw [← s4StepPath_rightLeaf 6 (s4Init 0), show 4 ^ 6 - 1 = 4095 by decide]
    exact s4StepPath6_eq 0 4095 (by decide) (by decide)
  have hlast1 : rightLeaf 6 (s4Init 1) = s4VecOf 8191 := by
    rw [← s4StepPath_rightLeaf 6 (s4Init 1), show 4 ^ 6 - 1 = 4095 by decide]
    exact s4StepPath6_eq 1 4095 (by decide) (by decide)
  have hlast2 : rightLeaf 6 (s4Init 2) = s4VecOf 12287 := by
    rw [← s4StepPath_rightLeaf 6 (s4Init 2), show 4 ^ 6 - 1 = 4095 by decide]
    exact s4StepPath6_eq 2 4095 (by decide) (by decide)
  rw [totalCase4Sym4Aux_eq 6,
      Fin.sum_univ_eq_sum_range (fun q => leafScore (s4VecOf ((q + 16383) % 16384)) (s4VecOf q))]
  have hrng : (Finset.range 16384) = Finset.range (4096 + 4096 + 4096 + 4096) :=
    congrArg Finset.range (by decide)
  rw [hrng, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [show (4 : ℕ) ^ 6 = 4096 by decide]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k < 4096 := Finset.mem_range.mp hk
    have hcur := s4StepPath6_eq 0 k (by decide) hkl
    rw [zero_mul, zero_add] at hcur
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, hcur, hlast3, show (0 + 16383) % 16384 = 16383 by decide]
    · have hprev := s4StepPath6_eq 0 (k - 1) (by decide) (by omega)
      rw [zero_mul, zero_add] at hprev
      simp only [hk0, ↓reduceIte, hcur, hprev, show (k + 16383) % 16384 = k - 1 by omega]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k < 4096 := Finset.mem_range.mp hk
    have hcur := s4StepPath6_eq 1 k (by decide) hkl
    rw [one_mul] at hcur
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, hcur, hlast0, add_zero, show (4096 + 16383) % 16384 = 4095 by decide]
    · have hprev := s4StepPath6_eq 1 (k - 1) (by decide) (by omega)
      rw [one_mul] at hprev
      simp only [hk0, ↓reduceIte, hcur, hprev, show (4096 + k + 16383) % 16384 = 4096 + (k - 1) by omega]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k < 4096 := Finset.mem_range.mp hk
    have hcur := s4StepPath6_eq 2 k (by decide) hkl
    rw [show 2 * 4096 + k = 4096 + 4096 + k by omega] at hcur
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, hcur, hlast1, add_zero, show (4096 + 4096 + 16383) % 16384 = 8191 by decide]
    · have hprev := s4StepPath6_eq 2 (k - 1) (by decide) (by omega)
      simp only [hk0, ↓reduceIte, hcur, hprev, show (4096 + 4096 + k + 16383) % 16384 = 2 * 4096 + (k - 1) by omega]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k < 4096 := Finset.mem_range.mp hk
    have hcur := s4StepPath6_eq 3 k (by decide) hkl
    rw [show 3 * 4096 + k = 4096 + 4096 + 4096 + k by omega] at hcur
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, hcur, hlast2, add_zero, show (4096 + 4096 + 4096 + 16383) % 16384 = 12287 by decide]
    · have hprev := s4StepPath6_eq 3 (k - 1) (by decide) (by omega)
      simp only [hk0, ↓reduceIte, hcur, hprev, show (4096 + 4096 + 4096 + k + 16383) % 16384 = 3 * 4096 + (k - 1) by omega]

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
