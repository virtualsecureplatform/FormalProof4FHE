module
public import FormalProof4FHE.TFHE.PBSAfterChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

/-- Exponential moment for one row, at 1/16 of the tilt used to control
a simultaneous maximum. The envelope includes all numerical perturbations. -/
def scaled (k : Bin) := ((envelope k:ℝ)^2)/16384

def majorant (k : Bin) : ℕ :=
  let u := (envelope k)^2
  9*16384^3 + 9*16384^2*u + 73728*u^2 + 2*u^3

theorem scaled_exp (k : Bin) : Real.exp (scaled k) ≤ majorant k / (9*16384^3:ℝ) := by
  have hx : 0 ≤ scaled k := by unfold scaled; positivity
  have h : |scaled k| ≤ 1 := by
    rw [abs_of_nonneg hx,scaled]
    have he : (envelope k:ℝ) ≤ 32 := by exact_mod_cast min_le_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) (envelope k)]
  have ht := (abs_le.mp (Real.exp_bound h (show (0:ℕ) < 3 by decide))).2
  rw [abs_of_nonneg hx] at ht
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  unfold majorant
  dsimp only
  push_cast
  unfold scaled at *
  linarith

theorem scaled_mean : (𝔼 k, Real.exp (scaled k)) ≤ Real.exp (2305/100000) := by
  have h : (∑ k, majorant k) * 100000 ≤ 102326 * 64 * (9*16384^3) := by
    rw [← List.sum_ofFn]
    decide +kernel
  refine (Finset.expect_le_expect (fun k _ => scaled_exp k)).trans ?_
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, ← Nat.cast_sum, Fintype.card_fin]
  have hc : ((∑ k, majorant k : ℕ):ℝ) * 100000 ≤ 102326*64*(9*16384^3) := by exact_mod_cast h
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2305/100000 by norm_num) 3)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [Nat.factorial]
  push_cast at hc
  linarith

theorem row_mgf {α : Type} [Fintype α] [Nonempty α] {f : α → Poly}
    (h : Spreads f 256) (r : Fin 3) :
    (𝔼 a, Real.exp (row r (f a)/16384)) ≤ Real.exp (2361/100) := by
  obtain ⟨g,hg⟩ := h
  choose e he using fun y : Index → Bin => hg (fun i => 64 * (64:ℤ)^r.val * (y i).val)
  apply perm_bound _ e
  intro a
  let b := fun i y => scaled (bin (g a i) r y)
  have hm (i) : (𝔼 y, Real.exp (b i y)) ≤ Real.exp (2305/100000) :=
    (Fintype.expect_equiv (bin (g a i) r) _ (fun k => Real.exp (scaled k)) (fun _ => rfl)).le.trans
      scaled_mean
  refine le_trans ?_ ((exp_product b hm).trans (Real.exp_le_exp.mpr (by norm_num [Index])))
  apply Finset.expect_le_expect
  intro y _
  apply Real.exp_le_exp.mpr
  rw [row,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨δ,hd,hv⟩ := he y a i
  rw [show 256 * (64 * (64:ℤ)^r.val * (y i).val) =
    128 * (128 * (64:ℤ)^r.val * (y i).val) by ring] at hv
  have hs : |(signedDigit 6 3 (f (e y a) i) r:ℝ)| ≤ (envelope (bin (g a i) r (y i)):ℝ) := by
    exact_mod_cast (show |signedDigit 6 3 (f (e y a) i) r| ≤
        (envelope (bin (g a i) r (y i)):ℤ) from by
          rw [← Int.natCast_natAbs]; exact_mod_cast moved _ _ _ _ _ hd hv)
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr (hs.trans (le_abs_self _))) (by norm_num)

theorem twice_grid {α : Type} {f : α → Poly} (h : Spreads f) : Spreads f 256 := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,fun z => ?_⟩
  obtain ⟨e,he⟩ := hg (fun i => 2*z i)
  refine ⟨e,fun a i => ?_⟩
  simpa only [← mul_assoc,show (128:ℤ)*2 = 256 by decide] using he a i

variable (p : Trial) (b : Bool) (r : Fin 3)
def value (j : RoundIdx) (old : Stored) := row r (difference p.addr j old b) / 16384

theorem value_zero (j : RoundIdx) (old : Stored) (h : ¬ Live p.addr j old) :
    value p b r j old = 0 := by
  have hz (i : Index) : signedDigit 6 3 (difference p.addr j old b i) r = 0 :=
    not_ne_iff.mp (fun hn => h ⟨(b,r),i,hn⟩)
  simp [value,row,hz]

theorem row_max (v : Poly) : row r v / 16384 ≤ 64 := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<16384),row]
  have ht (i : Index) : (signedDigit 6 3 (v i) r:ℝ)^2 ≤ (32:ℝ)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by norm_num : (0:ℝ)<32)]
    have h := signedDigit_le 6 3 (v i) r
    simpa only [show (halfStep 6:ℝ) = 32 by norm_num [halfStep]] using h
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem value_mean (ha : ActiveKey p.s) (j i : RoundIdx) (old : Stored) (hl : Live p.addr i old) :
    (𝔼 W, Real.exp (value p b r j (p.step i old W))) ≤ Real.exp (2361/100) := by
  by_cases hr : angle p.addr j % 2048 = 0
  · have hz (u : Stored) : ¬ Live p.addr j u := by
      rintro ⟨z,k,h⟩
      apply h
      rw [digits,diff_trivial _ _ _ hr]
      change signedDigit 6 3 0 z.2 = 0
      exact signedDigit_zero 6 3 (by decide) _
    have hz' (u) := value_zero p b r j u (hz u)
    simp only [hz',Real.exp_zero,Fintype.expect_const]
    exact Real.one_le_exp (by norm_num)
  cases b
  · exact row_mgf (twice_grid (advance_spreads p.t p.s p.x p.addr i j old hl hr)) r
  exact row_mgf (Body.advance_spreads p.t p.s p.x p.addr i j old ha hl hr) r

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
