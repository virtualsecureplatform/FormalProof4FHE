import FormalProof4FHE.LWE.GSWOneCircularWaveEnergyBound

/-! # From local Walsh coefficients to full transcripts over powers of two -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseWave
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction
open Finset
open MaskWave
open WaveEnergy

section

variable {q n m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Body" => (Fin m → ZMod q)
local notation "Rows" => Finset (Fin n)
local notation "Shift" => Bits n → (Fin m → ZMod q)
local notation "K" => Bits n

/-! ## Averaging by one response step -/

noncomputable def smooth (j : Pos) (u : Q) (F : Fn) (X : Raw) : ℝ :=
  𝔼 r : Q, F (inc j (u*r) X)

omit [NeZero q] in
theorem inc_zero (j : Pos) (X : Raw) : inc j 0 X = X := by simp [inc]

omit [NeZero q] in
theorem inc_inc (j : Pos) (u v : Q) (X : Raw) :
    inc j v (inc j u X) = inc j (u+v) X := by
  simp [inc,add_assoc,Pi.single_add]

theorem smooth_zero (j : Pos) (F : Fn) (X : Raw) :
    smooth j 0 F X = F X := by simp [smooth,inc_zero]

theorem smooth_step (j : Pos) (u : Q) (F : Fn) (X : Raw) (a : Q) :
    smooth j u F (inc j (u*a) X) = smooth j u F X := by
  refine Fintype.expect_equiv (Equiv.addLeft a) _ _ fun r ↦ ?_
  simp [inc_inc,mul_add]

theorem smooth_iter (j : Pos) (u v : Q) (F : Fn) (X : Raw) :
    smooth j u (smooth j (u*v) F) X = smooth j u F X := by
  unfold smooth
  rw [expect_comm]
  have hh (a : Q) : (𝔼 r : Q, F (inc j (u*v*a) (inc j (u*r) X))) = smooth j u F X := by
    refine Fintype.expect_equiv (Equiv.addRight (v*a)) _ _ fun r ↦ ?_
    simp [inc_inc,mul_add,mul_assoc]
  rw [show (𝔼 a : Q, 𝔼 r : Q, F (inc j (u*v*a) (inc j (u*r) X))) =
      𝔼 _ : Q, smooth j u F X from expect_congr rfl fun a _ ↦ hh a,expect_const univ_nonempty]
  rfl

theorem smooth_fixed (j : Pos) (u : Q) (F : Fn) (h : ∀ X, F (inc j u X) = F X)
    (X : Raw) : smooth j u F X = F X := by
  have he (a : ℕ) : F (inc j (u*a) X) = F X := by
    induction a with
    | zero => simp [inc_zero]
    | succ a ih =>
      rw [Nat.cast_succ,mul_add,mul_one,← inc_inc,h,ih]
  have hh (r : Q) : F (inc j (u*r) X) = F X := by
    simpa using he r.val
  simp only [smooth,hh,expect_const univ_nonempty]

/-! ## Each dyadic difference changes sign -/

theorem anti (j : Pos) (u : Q) (F : Fn) :
    Anti j u (fun X ↦ smooth j (u*2) F X - smooth j u F X) := by
  let S := smooth j (u*2) F
  let P : Fn := fun X ↦ S X + S (inc j u X)
  have hp (X : Raw) : P (inc j u X) = P X := by
    have hh := smooth_step j (u*2) F X 1
    rw [mul_one,mul_two] at hh
    simp only [P,S,inc_inc,mul_two,hh,add_comm]
  intro X
  have h0 (Y : Raw) : smooth j u F (inc j u Y) = smooth j u F Y := by
    simpa using smooth_step j u F Y 1
  have h1 (Y : Raw) : smooth j u S Y = smooth j u F Y := smooth_iter j u 2 F Y
  have hs : P X = smooth j u S X + smooth j u S (inc j u X) := by
    rw [← smooth_fixed j u P hp X]
    simp only [smooth,P,expect_add_distrib]
    congr 1
    refine expect_congr rfl fun r _ ↦ ?_
    rw [inc_inc,inc_inc,add_comm]
  rw [h1,h1,h0] at hs
  dsimp only [P,S] at hs
  dsimp only
  rw [h0]
  linarith only [hs]

def Small (w : ℕ) (z : Shift) (β : ℝ) (F : Fn) : Prop :=
  ∀ j t, t < w → ∃ T, ∀ y : Body, mass z T j t (fun X ↦ F (X.1,X.2+y)) ≤ β

theorem smooth_mass {z : Shift} {β : ℝ} {j : Pos} {t : ℕ} {T : Rows} {F : Fn}
    (h : ∀ a, mass z T j t (fun X ↦ F (inc j a X)) ≤ β) (u : Q) :
    mass z T j t (smooth j u F) ≤ β := by
  refine le_trans (b := 𝔼 a : Q, mass z T j t (fun X ↦ F (inc j (u*a) X)))
    ?_ (expect_le univ_nonempty fun a _ ↦ h _)
  unfold mass
  rw [expect_comm (f := fun a s ↦ 𝔼 A, |corr T j t s (fun X ↦ F (inc j (u*a) X)) (emit z s A)|)]
  refine expect_le_expect fun s _ ↦ ?_
  rw [expect_comm]
  refine expect_le_expect fun A _ ↦ ?_
  unfold corr smooth
  simp only [mul_expect]
  rw [expect_comm]
  exact abs_expect_le _ _

theorem diff_mass (z : Shift) (T : Rows) (j : Pos) (t : ℕ) (F G : Fn) :
    mass z T j t (fun X ↦ F X - G X) ≤ mass z T j t F + mass z T j t G := by
  unfold mass
  rw [← expect_add_distrib]
  refine expect_le_expect fun s _ ↦ ?_
  rw [← expect_add_distrib]
  refine expect_le_expect fun A _ ↦ ?_
  simp only [corr,mul_sub,expect_sub_distrib]
  exact abs_sub _ _

/-! ## Telescoping the powers of two -/

noncomputable def dist (z : Shift) (F G : Fn) : ℝ :=
  𝔼 s, |(𝔼 A, F (emit z s A)) - 𝔼 A, G (emit z s A)|

def moved (F : Fn) (y : Body) : Fn := fun X ↦ F (X.1,X.2+y)

theorem triangle (z : Shift) (F G H : Fn) :
    dist z F H ≤ dist z F G + dist z G H := by
  unfold dist
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

theorem steps (hq : q = 2^w) {z : Shift} {β : ℝ} {F : Fn} (h : Small w z β F)
    (j : Pos) (y : Body) {t : ℕ} (ht : t < w) :
    dist z (smooth j (2^(t+1)) (moved F y)) (smooth j (2^t) (moved F y)) ≤ β + β := by
  obtain ⟨T,hT⟩ := h j t ht
  have hm (u : Q) : mass z T j t (smooth j u (moved F y)) ≤ β := by
    apply smooth_mass
    intro a
    simp only [moved,inc,add_assoc]
    exact hT ((Pi.single j a : Body) + y)
  have hh := (anti j (2^t) (moved F y)).bound hq ht z T
  simp only [expect_sub_distrib] at hh
  rw [pow_succ]
  exact hh.trans ((diff_mass _ _ _ _ _ _).trans (add_le_add (hm _) (hm _)))

theorem layers (hq : q = 2^w) {z : Shift} {β : ℝ} {F : Fn} (h : Small w z β F)
    (j : Pos) (y : Body) {t : ℕ} (ht : t ≤ w) :
    dist z (smooth j (2^t) (moved F y)) (smooth j 1 (moved F y)) ≤ t * (β + β) := by
  induction t with
  | zero => simp [dist]
  | succ t ih =>
    refine (triangle _ _ (smooth j (2^t) (moved F y)) _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (steps hq h j y ht) (ih (Nat.le_of_succ_le ht))

theorem column (hq : q = 2^w) {z : Shift} {β : ℝ} {F : Fn} (h : Small w z β F)
    (j : Pos) (y : Body) (a : Q) :
    dist z (moved F y) (moved F (Pi.single j a + y)) ≤ 4 * w * β := by
  have hu : (2:Q)^w = 0 := by
    simpa only [hq,Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self q)
  have hl (x : Body) := layers hq h j x (le_refl w)
  have hz : ∀ G : Fn, smooth j 0 G = G := fun G ↦ funext (smooth_zero j G)
  simp only [hu,hz] at hl
  have hh : smooth j 1 (moved F (Pi.single j a + y)) = smooth j 1 (moved F y) := by
    funext X
    have he := smooth_step j 1 (moved F y) X a
    simp only [one_mul,smooth,inc,moved,add_assoc] at he ⊢
    rw [← he]
    refine expect_congr rfl fun r _ ↦ ?_
    rw [add_left_comm (Pi.single j r : Body) (Pi.single j a : Body)]
  have hr := hl (Pi.single j a + y)
  rw [hh,show ∀ G H, dist z G H = dist z H G from
    fun G H ↦ expect_congr rfl fun s _ ↦ abs_sub_comm _ _] at hr
  refine (triangle _ _ _ _).trans ((add_le_add (hl y) hr).trans_eq ?_)
  ring

/-! ## All columns and uniform responses -/

theorem translations (hq : q = 2^w) {z : Shift} {β : ℝ} {F : Fn} (h : Small w z β F)
    (y : Body) : dist z F (moved F y) ≤ m * (4 * w * β) := by
  have hs (S : Finset Pos) :
      dist z F (moved F (∑ j ∈ S, Pi.single j (y j))) ≤ S.card * (4 * w * β) := by
    induction S using Finset.induction_on with
    | empty => simp [dist,moved]
    | @insert i S hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (triangle _ _ _ _).trans (add_le_add ih (column hq h i _ _))
  simpa only [univ_sum_single,card_univ,Fintype.card_fin] using hs univ

theorem randomize (z : Shift) (s : K) (F : Fn) :
    (𝔼 y, 𝔼 A, moved F y (emit z s A)) = 𝔼 X, F X := by
  rw [expect_comm,NativePad.avg_prod F]
  refine expect_congr rfl fun A _ ↦ ?_
  exact Fintype.expect_equiv (Equiv.addLeft (emit z s A).2) _ _ fun _ ↦ rfl

/-- It suffices to bound a local Walsh coefficient for each column and
level. The probes may be different for every pair. -/
theorem comparison (hq : q = 2^w) {z : Shift} {β : ℝ} {F : Fn} (h : Small w z β F) :
    deviation z F ≤ 4*m*w*β := by
  refine le_trans (b := 𝔼 y, dist z F (moved F y)) ?_ ?_
  · unfold dist
    rw [expect_comm]
    refine expect_le_expect fun s _ ↦ ?_
    rw [← randomize z s F]
    refine le_trans ?_ (abs_expect_le _ _)
    rw [expect_sub_distrib,expect_const univ_nonempty]
  · exact expect_le univ_nonempty fun y _ ↦ (translations hq h y).trans_eq (by ring)

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseWave
