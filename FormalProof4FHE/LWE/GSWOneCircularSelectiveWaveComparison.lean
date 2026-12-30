import FormalProof4FHE.LWE.GSWOneCircularExteriorBudgetSecurity

/-! # Comparing offsets on selected response levels -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SelectiveWave
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction
open Finset
open MaskWave
open WaveEnergy
open ResponseWave

section

variable {q n m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "Pos" => Fin m
local notation "Body" => (Fin m → ZMod q)
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Shift" => Bits n → (Fin m → ZMod q)
local notation "K" => Bits n

/-! ## Changing the high digits of selected responses -/

/-- A starting level may depend on the column. Taking it equal to the
width makes all conditions for that column vacuous. -/
def Above (w : ℕ) (a : Pos → ℕ) (z : Shift) (β : ℝ) (F : Fn) : Prop :=
  ∀ j t, a j ≤ t → t < w → ∃ T, ∀ y : Body, mass z T j t (moved F y) ≤ β

variable {a : Fin m → ℕ} {z : Bits n → Fin m → ZMod q} {β : ℝ}
  {F : BatchTranscript (ZMod q) n m → ℝ}

theorem layers_from (hq : q = 2^w) (h : Above w a z β F)
    (j : Pos) (y : Body) {l : ℕ} (hl : a j + l ≤ w) :
    ResponseWave.dist z (smooth j (2^(a j + l)) (moved F y)) (smooth j (2^(a j)) (moved F y)) ≤
      l * (β + β) := by
  induction l with
  | zero => simp [ResponseWave.dist]
  | succ l ih =>
    have ht : a j + l < w := by omega
    obtain ⟨T,hT⟩ := h j _ (Nat.le_add_right _ _) ht
    have hm (u : Q) : mass z T j (a j+l) (smooth j u (moved F y)) ≤ β := by
      apply smooth_mass
      intro v
      simp only [moved,inc,add_assoc]
      exact hT ((Pi.single j v : Body) + y)
    have hh := (anti j (2^(a j+l)) (moved F y)).bound hq ht z T
    simp only [expect_sub_distrib] at hh
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * (β+β)) (β+β)]
    refine (triangle _ _ (smooth j (2^(a j+l)) (moved F y)) _).trans
      (add_le_add ?_ (ih ht.le))
    rw [← Nat.add_assoc,pow_succ]
    exact hh.trans ((diff_mass _ _ _ _ _ _).trans (add_le_add (hm _) (hm _)))

theorem column_from (hq : q = 2^w) (h : Above w a z β F)
    (j : Pos) (y : Body) (v : Q) :
    ResponseWave.dist z (moved F y) (moved F (Pi.single j (2^(a j)*v) + y)) ≤ 4 * (w - a j:ℕ) * β := by
  have hu : (2:Q)^w = 0 := by
    simpa only [hq,Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self q)
  rcases le_total w (a j) with hj|hj
  · rw [show (2:Q)^(a j) = 0 by rw [← Nat.add_sub_of_le hj,pow_add,hu,zero_mul],
        Nat.sub_eq_zero_of_le hj]
    simp [ResponseWave.dist]
  have hl (x : Body) := layers_from hq h j x (Nat.add_sub_of_le hj).le
  have hz : ∀ G : Fn, smooth j 0 G = G := fun G ↦ funext (smooth_zero j G)
  simp only [Nat.add_sub_of_le hj,hu,hz] at hl
  have hh : smooth j (2^(a j)) (moved F (Pi.single j (2^(a j)*v) + y)) =
      smooth j (2^(a j)) (moved F y) := by
    funext X
    have he := smooth_step j (2^(a j)) (moved F y) X v
    rw [← he]
    refine expect_congr rfl fun r _ ↦ ?_
    simp only [inc,moved,add_assoc]
    rw [add_left_comm (Pi.single j (_ * r) : Body) (Pi.single j _ : Body)]
  have hr := hl (Pi.single j (2^(a j)*v) + y)
  rw [hh,show ∀ G H, ResponseWave.dist z G H = ResponseWave.dist z H G from
    fun G H ↦ expect_congr rfl fun s _ ↦ abs_sub_comm _ _] at hr
  refine (triangle _ _ _ _).trans ((add_le_add (hl y) hr).trans_eq ?_)
  ring

/-! ## Hiding arbitrary multiples of a column-dependent power of two -/

def multiples (a : Pos → ℕ) (y : Body) : Body := fun j ↦ 2^(a j)*y j

theorem partial_sum (hq : q = 2^w) (h : Above w a z β F) (hb : 0 ≤ β) (y : Body) :
    ResponseWave.dist z F (moved F (multiples a y)) ≤ 4*m*w*β := by
  have hs (C : Finset Pos) :
      ResponseWave.dist z F (moved F (∑ j ∈ C, Pi.single j (multiples a y j))) ≤
        C.card * (4 * w * β) := by
    induction C using Finset.induction_on with
    | empty => simp [ResponseWave.dist,moved]
    | @insert i C hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      refine (triangle _ _ _ _).trans (add_le_add ih ((column_from hq h i _ (y i)).trans ?_))
      gcongr
      exact Nat.sub_le _ _
  simpa only [univ_sum_single,card_univ,Fintype.card_fin,mul_assoc,mul_left_comm,mul_comm]
    using hs univ

/-- Secret-dependent shifts above the specified levels suffice.
The benchmark may itself depend on the secret. -/
def SameLow (a : Pos → ℕ) (z z₀ : Shift) : Prop :=
  ∀ s, ∃ y, z s = z₀ s + multiples a y

theorem average_eq {z₀ : Shift} (he : SameLow a z z₀) (s : K) (F : Fn) :
    (𝔼 y, 𝔼 A, moved F (multiples a y) (emit z s A)) =
    (𝔼 y, 𝔼 A, moved F (multiples a y) (emit z₀ s A)) := by
  obtain ⟨u,hu⟩ := he s
  refine Fintype.expect_equiv (Equiv.addLeft u) _ _ fun v ↦ ?_
  have hm : multiples a (u+v) = multiples a u + multiples a v := by
    ext j
    simp [multiples,mul_add]
  simp only [moved,emit,hu,Equiv.coe_addLeft,hm,add_assoc]

theorem uniform_move (F : Fn) (y : Body) :
    (𝔼 X, moved F y X) = 𝔼 X, F X :=
  Fintype.expect_equiv (Equiv.addRight (0,y)) _ _ fun X ↦ by cases X; simp [moved]

theorem lift (hq : q = 2^w) (h : Above w a z β F) (hb : 0 ≤ β)
    {z₀ : Shift} (he : SameLow a z z₀) {δ : ℝ}
    (h₀ : ∀ y, deviation z₀ (moved F y) ≤ δ) :
    deviation z F ≤ 4*m*w*β + δ := by
  let G := fun y ↦ moved F (multiples a y)
  have hv (s : K) := average_eq he s F
  refine le_trans (b := 𝔼 y, (ResponseWave.dist z F (G y) + deviation z₀ (G y))) ?_
    (expect_le univ_nonempty fun y _ ↦ add_le_add (partial_sum hq h hb y) (h₀ _))
  unfold ResponseWave.dist deviation
  simp only [← expect_add_distrib]
  rw [expect_comm univ (univ : Finset (K))]
  refine expect_le_expect fun s _ ↦ ?_
  rw [expect_add_distrib]
  refine (abs_sub_le _ (𝔼 y, 𝔼 A, G y (emit z s A)) _).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (abs_expect_le _ _)
    rw [expect_sub_distrib,expect_const univ_nonempty]
  refine le_trans ?_ (abs_expect_le _ _)
  simp only [G,expect_sub_distrib,uniform_move,expect_const univ_nonempty,hv s]
  exact le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.SelectiveWave
