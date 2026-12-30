import FormalProof4FHE.LWE.GSWOneCircularRoundingTailProbability

/-! # Nearest rounding to a uniform public query -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundingTail
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux rounds)
open RefreshStep (Near liftBit value)
open PublicRefresh (row put withRow)
open UniversalShuffle (integrate)
open DigitRound (chop)
open HelperEntropy (high)
open BoundedMoment
open RandomPhase (top)
open RefreshTrace (Slots)

open CoarseQuery (inflate shrink move Interior risk)

/-! ## The phase error for nearest rounding and the marginal query law -/

section

variable {d q : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "Ks" => Bits d
local notation "A" => Fin d → ZMod q
local notation "Big" => (Fin d → ZMod q) × ZMod q
variable {u v : ℕ} [NeZero u] [NeZero v]
local notation "U" => ZMod u
local notation "Small" => (Fin d → ZMod v) × ZMod v
local notation "mag" => LatticeCrypto.centeredRepr

def push (u : ℕ) (a : A) : A := fun i ↦ a i + ↑(u/2:ℕ)
def adjust (u : ℕ) (Y : Big) : Big := (push u Y.1,Y.2)

def rem (u : ℕ) (b : Bool) (x : R) : ℤ :=
  if b then ((x.val:ZMod u).val:ℤ) - (↑(u/2:ℕ):ℤ) else 0

omit [NeZero q] [NeZero u] in
theorem bias (s : Ks) (a : A) :
    |2 * (∑ i, rem u (s i) (a i)) - total u s a| ≤ (d:ℤ) := by
  rw [total,mul_sum,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (b := ∑ _ : Fin d, (1:ℤ)) (sum_le_sum fun i _ ↦ ?_) (by simp)
  rw [abs_le]
  unfold rem step
  split <;> omega

theorem residue (hq : q = u*v) (s : Ks) (a : A) :
    binaryEmbed s ⬝ᵥ (a - (high hq ∘ chop u v ∘ push u a)) =
      ((∑ i, rem u (s i) (push u a i) : ℤ):R) := by
  rw [dotProduct,Int.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have he := DigitRound.split hq (push u a i)
  cases hi : s i
  · simp [binaryEmbed,hi,rem]
  simp only [binaryEmbed,hi,↓reduceIte,one_mul,Pi.sub_apply,Function.comp_apply,rem,
    Int.cast_sub,Int.cast_natCast]
  have hx : a i = push u a i - (↑(u/2:ℕ):R) := by simp [push]
  conv_lhs => lhs; rw [hx]
  rw [sub_right_comm,sub_eq_iff_eq_add.mpr he]

theorem bound (hq : q = u*v) {m : ℕ} (hm : 2*u+d ≤ m*u)
    (s : Ks) (Y : Big) (hb : (total u s (push u Y.1)).natAbs ≤ m*u) :
    (mag (value s Y - value s (inflate hq (shrink u v (adjust u Y))))).natAbs ≤ m*u := by
  let a := push u Y.1
  let e : ℤ := ∑ i, rem u (s i) (a i)
  let t : ℕ := (Y.2.val:U).val
  have he : value s Y - value s (inflate hq (shrink u v (adjust u Y))) =
      ((t:ℤ)-e:R) := by
    have hb' : Y.2 - high hq (chop u v Y.2) = (t:R) :=
      sub_eq_iff_eq_add.mpr (DigitRound.split hq Y.2)
    change Y.2 - binaryEmbed s ⬝ᵥ Y.1 -
      (high hq (chop u v Y.2) - binaryEmbed s ⬝ᵥ (high hq ∘ chop u v ∘ push u Y.1)) = _
    rw [sub_sub_sub_comm,← dotProduct_sub,residue hq,hb',Int.cast_natCast]
  rw [he,← Int.cast_sub]
  refine (centeredRepr_intCast_natAbs_le _).trans ?_
  have hl : t < u := (Y.2.val:U).val_lt
  have hx : |2 * e - total u s (push u Y.1)| ≤ (d:ℤ) := bias s a
  rw [abs_le] at hx
  omega

theorem uniform (hq : q = u*v) (F : Small → ℝ) :
    (𝔼 Y : Big, F (shrink u v (adjust u Y))) = 𝔼 Z, F Z := by
  refine Eq.trans ?_ (CoarseQuery.uniform hq F)
  let offset : Big := (fun _ ↦ ↑(u/2:ℕ),0)
  refine Fintype.expect_equiv (Equiv.addRight offset) _ _ fun Y ↦ ?_
  have he : Y + offset = adjust u Y := by
    refine Prod.ext rfl ?_
    simp [offset,adjust]
  exact congrArg (fun X ↦ F (shrink u v X)) he.symm

end

/-! ## The same interior intervals outside a small exceptional set -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))

variable {v : ℕ} [NeZero v]
local notation "SmallRow" => (Fin (aux k) → ZMod v) × ZMod v

variable {l : ℕ}

variable {u : ℕ} [NeZero u]
local notation "Draw" => SmudgedRow.Draw k
local notation "enc" => SmudgedRow.encrypt k
local notation "margin" => (2^(width (FreeSet.index k)-6) : ℕ)
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
variable {m : ℕ}

def short (u v : ℕ) (Y : Row) : (Fin (aux k) → ZMod v) × ZMod v :=
  shrink u v (adjust u (move Y))

omit [NeZero u] in
theorem inside (hr : SmudgedRow.Ready k) (hq : p = u*v) (s : Ks) (b : Bool)
    (Z : SmallRow)
    (h : Near s (inflate hq Z) (liftBit p b + (↑(p/4:ℕ):R)) (15*margin)) :
    Interior v (value s Z).val := by
  let x := value s Z
  rw [Near,CoarseQuery.inflated hq] at h
  have he := CoarseQuery.inside k hr b (high hq x) h
  have hu : 0 < u := Nat.pos_of_ne_zero fun hu ↦
    (NeZero.ne p) (hq.trans (by rw [hu,zero_mul]))
  have hl : u*x.val < p := (Nat.mul_lt_mul_of_pos_left x.val_lt hu).trans_eq hq.symm
  have hx : (high hq x).val = u*x.val := ZMod.val_natCast_of_lt hl
  rw [hx,hq] at he
  unfold Interior at he
  simp only [mul_left_comm 64 u,mul_left_comm 31 u,mul_left_comm 33 u,mul_left_comm 63 u,
    Nat.mul_le_mul_left_iff hu] at he
  exact he

theorem good (hr : SmudgedRow.Ready k) (hq : p = u*v) (hv : v = 64*m)
    (hm : 2*u+d ≤ m*u) (s : Ks) (r : Draw)
    (hb : (total u s (push u r.1)).natAbs ≤ m*u) :
    Interior v (value s (short k u v (enc s r))).val ∧
    top (value s (short k u v (enc s r))) = r.2.1 := by
  obtain ⟨hp,ht⟩ := CoarseQuery.bounds k hr
  have hh : m*u = margin := by
    have hu : p = 64*(m*u) := by rw [hq,hv]; ring
    omega
  let Y := enc s r
  let Z := short k u v Y
  have he : Near s (inflate hq Z) (liftBit p r.2.1 + (↑(p/4:ℕ):R)) (15*margin) := by
    have hx : value s (inflate hq Z) - (liftBit p r.2.1 + (↑(p/4:ℕ):R)) =
        (value s Y - liftBit p r.2.1) - (value s (move Y) - value s (inflate hq Z)) := by
      rw [CoarseQuery.move_value]
      abel
    rw [Near,hx]
    refine (centeredRepr_sub_natAbs_le _ _).trans ?_
    exact (Nat.add_le_add (CoarseQuery.near_draw k s r) (bound hq hm s (move Y) hb)).trans
      (by omega)
  refine ⟨inside k hr hq s _ _ he,?_⟩
  rw [← CoarseQuery.same hq (by omega),← CoarseQuery.inflated hq]
  have hpos : 0 < p := NeZero.pos _
  exact CoarseQuery.center (by omega) _ _ (Nat.lt_of_le_of_lt he (by omega))

theorem density (hr : SmudgedRow.Ready k) (hl : 16 ≤ rounds k) (hq : p = u*v)
    (s : Ks) (F : SmallRow → ℝ) (hf : ∀ Z, 0 ≤ F Z) :
    (𝔼 r : Draw, F (short k u v (enc s r))) ≤ 2 * 𝔼 Z, F Z := by
  have hc : Fintype.card (Row) ≤ 2 * Fintype.card (Draw) := by
    simp only [SmudgedRow.Draw,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card]
    rw [mul_left_comm 2]
    obtain ⟨hp,ht⟩ := CoarseQuery.bounds k hr
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hd,_,he⟩ := CoarseRefresh.bounds k hl
  have hi := CoarseQuery.unique_draw k hr (CoarseRefresh.split k) hd he s
  have h := BitContraction.compare hc _ hi
    (fun X ↦ F (shrink u v (adjust u X))) (fun _ ↦ hf _)
  rw [Nat.cast_ofNat,uniform hq F] at h
  exact h

omit [NeZero v] in
theorem misses (hq : p = u*v) (hd : 0 < d) (hm : 16*d*(Nat.log 2 d+1) ≤ m^2) (s : Ks) :
    (d:ℝ)^3 * (𝔼 r : Draw, bad u m s (push u r.1)) ≤ 1 := by
  have he : (𝔼 r : Draw, bad u m s (push u r.1)) = 𝔼 a : A₀, bad u m s a := by
    rw [NativePad.avg_prod]
    simp only [expect_const univ_nonempty]
    exact Fintype.expect_equiv (Equiv.addRight (fun _ ↦ (↑(u/2:ℕ):R))) _ _ (fun _ ↦ rfl)
  rw [he]
  exact small u ⟨v,hq⟩ hd (Nat.lt_pow_succ_log_self (by decide) _) hm s

end

/-! ## The average fresh error pays only the short query risk and rounding tail -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

variable {v : ℕ} [NeZero v]
local notation "SmallRow" => (Fin (aux k) → ZMod v) × ZMod v

variable {l : ℕ}

variable {u : ℕ} [NeZero u]
local notation "Draw" => SmudgedRow.Draw k
local notation "loss" => CoarseQuery.loss k
variable {m : ℕ}

def feed (hq : p = u*v) (c : Col) (X : Tr) :=
  put k c X (inflate hq (short k u v (row k c X)))

def run (hq : p = u*v) (c : Col) (V : Map) : Map := V ∘ feed k hq c

noncomputable def penalty (u m : ℕ) := 𝔼 s : Ks, 𝔼 r : Draw, bad u m s (push u r.1)

omit [NeZero v] in
theorem penalty_bound (hq : p = u*v) (hd : 0 < d) (hm : 16*d*(Nat.log 2 d+1) ≤ m^2) :
    (d:ℝ)^3 * penalty k u m ≤ 1 := by
  rw [penalty,mul_expect]
  exact (expect_le_expect fun s _ ↦ misses k hq hd hm s).trans (expect_const univ_nonempty _).le

omit [NeZero u] in
theorem positive (hq : p = u*v) (c : Col) (V : Map) (s : Ks) (X : Tr) (Z : SmallRow) :
    0 ≤ loss hq c V s X Z := by
  unfold CoarseQuery.loss
  split
  · exact (BitContraction.span_miss _ _ _ _ _).1
  exact le_rfl

theorem local_bound (hr : SmudgedRow.Ready k) (hl : 16 ≤ rounds k) (hq : p = u*v)
    (hv : v = 64*m) (hm : 2*u+d ≤ m*u) (c : Col) (V : Map) (s : Ks) (X : Tr) :
    SmudgedRow.errorRate k s (withRow k c X (run k hq c V)) ≤
      2 * (𝔼 Z, loss hq c V s X Z) + (𝔼 r : Draw, bad u m s (push u r.1)) := by
  refine le_trans ?_ (add_le_add
    (density k hr hl hq s _ (positive k hq c V s X)) le_rfl)
  rw [← expect_add_distrib,SmudgedRow.errorRate]
  apply expect_le_expect
  intro r _
  by_cases hb : (total u s (push u r.1)).natAbs ≤ m*u
  · obtain ⟨h₁,h₂⟩ := good k hr hq hv hm s r hb
    rw [bad,ite_eq_left hb,add_zero,CoarseQuery.loss,ite_eq_left h₁,h₂]
    simp only [SmudgedRow.loss,withRow,run,Function.comp_apply,feed,PublicRefresh.read,
      PublicRefresh.write,BitContraction.missAt,le_refl]
  rw [bad,ite_eq_right hb]
  refine le_trans ?_ (le_add_of_nonneg_left (positive k _ _ _ _ _ _))
  unfold SmudgedRow.loss
  split <;> norm_num

theorem transfer (hr : SmudgedRow.Ready k) (hl : 16 ≤ rounds k) (hq : p = u*v)
    (hv : v = 64*m) (hm : 2*u+d ≤ m*u) (c : Col) (V : Map) :
    AverageRefresh.risk k c (run k hq c V) ≤ 2 * risk k hq c V + penalty k u m := by
  rw [CoarseQuery.risk,penalty,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun s _ ↦ ?_
  rw [AverageRefresh.conditional,← expectation_const_mul]
  rw [← expectation_const (trial s) (𝔼 r : Draw, bad u m s (push u r.1))]
  rw [← expectation_add]
  exact integrate _ (local_bound k hr hl hq hv hm c V s)

omit [NeZero u] in
theorem keeps (hq : p = u*v) {c : Col} {j : ℕ → Col} {V : Map} (hj : Slots k c j V) :
    Slots k c j (run k hq c V) := by
  refine ⟨hj.apart,hj.distinct,?_⟩
  intro i hi X Y
  simp only [run,Function.comp_apply,feed,RefreshTrace.other k (Ne.symm (hj.apart i)),
    RefreshTrace.commute k (hj.apart i),hj.ignore i hi]

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundingTail
