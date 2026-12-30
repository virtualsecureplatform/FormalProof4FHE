import FormalProof4FHE.LWE.GSWOneCircularRandomCircuitSecurity

/-! # One uniform query with logarithmically many bits per coordinate -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CoarseQuery
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open RefreshStep (Near liftBit value)
open PublicRefresh (row put withRow)
open UniversalShuffle (integrate)
open DigitRound (chop)
open HelperEntropy (high)
open BoundedMoment
open RandomPhase (top)
open RefreshTrace (Slots)

/-! ## Uniform short coefficients and a phase digit -/

section
variable {d q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "R" => ZMod q
local notation "Q" => ZMod v
local notation "U" => ZMod u
local notation "Ks" => Bits d
local notation "Big" => (Fin d → ZMod q) × ZMod q
local notation "Small" => (Fin d → ZMod v) × ZMod v
local notation "mag" => LatticeCrypto.centeredRepr

def shrink (u v : ℕ) (Y : Big) : (Fin d → ZMod v) × ZMod v :=
  (chop u v ∘ Y.1,chop u v Y.2)

def inflate (hq : q = u*v) (Z : Small) : Big := (high hq ∘ Z.1, high hq Z.2)

theorem shift (hq : q = u*v) (Y : Big) (Z : Small) :
    shrink u v (Y + inflate hq Z) = shrink u v Y + Z := by
  apply Prod.ext
  · exact funext fun _ ↦ DigitRound.chop_add hq _ _
  exact DigitRound.chop_add hq _ _

theorem uniform (hq : q = u*v) (F : Small → ℝ) :
    (𝔼 Y : Big, F (shrink u v Y)) = 𝔼 Z, F Z := by
  have he (Z : Small) : (𝔼 Y : Big, F (shrink u v Y)) =
      𝔼 Y : Big, F (shrink u v Y + Z) := by
    exact (Fintype.expect_equiv (Equiv.addRight (inflate hq Z))
      _ _ fun Y ↦ congrArg F (shift hq Y Z).symm).symm
  conv_lhs => rw [← expect_const (ι := Small) univ_nonempty (𝔼 Y : Big, F (shrink u v Y))]
  rw [expect_congr rfl (fun Z _ ↦ he Z)]
  rw [expect_comm]
  conv_rhs => rw [← expect_const (ι := Big) univ_nonempty (𝔼 Z, F Z)]
  exact expect_congr rfl fun Y _ ↦ Fintype.expect_equiv (Equiv.addLeft (shrink u v Y))
    _ _ fun _ ↦ rfl

omit [NeZero q] [NeZero u] in
theorem inflated (hq : q = u*v) (s : Ks) (Z : Small) :
    value s (inflate hq Z) = high hq (value s Z) := by
  simp only [value,inflate,map_sub,dotProduct,map_sum,Function.comp_apply]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  cases hi : s i <;> simp [binaryEmbed,hi]

omit [NeZero q] in
theorem same (hq : q = u*v) (hv : v = 2*(v/2)) (x : Q) :
    top (high hq x) = top x := by
  have he : q/2 = u*(v/2) := by
    have : q = 2*(u*(v/2)) := by rw [mul_left_comm,← hv,← hq]
    omega
  have hl : u*x.val < q := hq ▸ Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos u)
  change decide (q/2 ≤ (↑(u*x.val):R).val) = decide (v/2 ≤ x.val)
  simp only [he,ZMod.val_natCast_of_lt hl,Nat.mul_le_mul_left_iff (NeZero.pos u)]

theorem close (hq : q = u*v) (x : R) :
    (mag (x - high hq (chop u v x))).natAbs ≤ u := by
  have he : x - high hq (chop u v x) = ((x.val:U).val:R) :=
    sub_eq_iff_eq_add.mpr (DigitRound.split hq x)
  rw [he]
  exact (centeredRepr_natCast_natAbs_le _).trans (x.val:U).val_lt.le

theorem error (hq : q = u*v) (s : Ks) (Y : Big) :
    (mag (value s Y - value s (inflate hq (shrink u v Y)))).natAbs ≤ (d+1)*u := by
  let Z := inflate hq (shrink u v Y)
  have h : value s Y - value s Z = (Y.2 - Z.2) - binaryEmbed s ⬝ᵥ (Y.1 - Z.1) := by
    rw [dotProduct_sub,value,value]
    abel
  rw [h,add_mul,one_mul,add_comm]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (close hq Y.2) ?_)
  exact HelperEntropy.inner_bound s
    (Matrix.of fun i (_ : Fin 1) ↦ Y.1 i - Z.1 i) u (fun i _ ↦ close hq (Y.1 i)) 0

def move (Y : Big) : Big := (Y.1,Y.2 + ↑(q/4:ℕ))

omit [NeZero q] in
theorem move_value (s : Ks) (Y : Big) :
    value s (move Y) = value s Y + ↑(q/4:ℕ) := by
  rw [value,move,value]
  exact add_sub_right_comm _ _ _

omit [NeZero q] in
theorem center (hq : q = 4*(q/4)) (b : Bool) (x : R)
    (h : (mag (x - (liftBit q b + (↑(q/4:ℕ):R)))).natAbs < q/4) : top x = b := by
  let z := if b then q/2 else 0
  let e := mag (x - (liftBit q b + (↑(q/4:ℕ):R)))
  let a := (z:ℤ) + (q/4:ℕ) + e
  have ht : (z:R) = liftBit q b := by cases b <;> simp [z,liftBit]
  have ha : (a:R) = x := by
    simp only [a,Int.cast_add,Int.cast_natCast,ht,e,← LatticeCrypto.centeredRepr_intCast]
    abel
  change e.natAbs < q/4 at h
  have hb : 0 ≤ a ∧ a < q := by unfold a z; split <;> omega
  have hx : (a.toNat:R) = x := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hb.1,ha]
  rw [top,← hx,ZMod.val_natCast_of_lt (by omega)]
  cases b <;> simp only [a,z,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,decide_eq_false_iff_not]
    <;> omega

theorem adjusted (hq : q = u*v) {s : Ks} {Y : Big} {b : Bool} {r : ℕ}
    (hy : Near s Y (liftBit q b) r) :
    Near s (inflate hq (shrink u v (move Y))) (liftBit q b + (↑(q/4:ℕ):R)) (r+(d+1)*u) := by
  let Z := inflate hq (shrink u v (move Y))
  have hx : value s Z - (liftBit q b + (↑(q/4:ℕ):R)) =
      (value s Y - liftBit q b) - (value s (move Y) - value s Z) := by
    rw [move_value]
    abel
  rw [Near,hx]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hy (error hq s (move Y)))

theorem read (hq : q = u*v) (he : q = 4*(q/4)) (hv : v = 2*(v/2))
    {s : Ks} {Y : Big} {b : Bool} {r : ℕ} (hr : r+(d+1)*u < q/4)
    (hy : Near s Y (liftBit q b) r) : top (value s (shrink u v (move Y))) = b := by
  rw [← same hq hv,← inflated hq]
  exact center he b _ (Nat.lt_of_le_of_lt (adjusted hq hy) hr)

end

/-! ## The fresh wide-error experiment fits inside the two half intervals -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "mag" => LatticeCrypto.centeredRepr

variable {v : ℕ} [NeZero v]
local notation "SmallRow" => (Fin (aux k) → ZMod v) × ZMod v

variable {l : ℕ}

variable {u : ℕ} [NeZero u]
local notation "tol" => SmudgedRow.tolerance k
local notation "Draw" => SmudgedRow.Draw k
local notation "enc" => SmudgedRow.encrypt k
local notation "margin" => (2^(width (FreeSet.index k)-6) : ℕ)

theorem bounds (hr : SmudgedRow.Ready k) :
    p = 64 * margin ∧ tol = 14 * margin := by
  have hw := hr.large
  rw [SmudgedRow.tolerance,show p = 2^w by unfold modulus; rfl]
  constructor
  · rw [show 64 = 2^6 by decide,← pow_add,show 6+(w-6)=w by omega]
  rw [show w-5=w-6+1 by omega,pow_succ]
  ring

omit [NeZero v] [NeZero u] in
theorem small (hr : SmudgedRow.Ready k) (hq : p = u*v) (hd : 64*(d+1) ≤ v) :
    tol+(d+1)*u ≤ 15*margin ∧ 15*margin < p/4 := by
  obtain ⟨hp,ht⟩ := bounds k hr
  have hu := Nat.mul_le_mul_right u hd
  rw [mul_assoc,mul_comm v,← hq] at hu
  have : 0 < p := NeZero.pos _
  omega

theorem near_draw (s : Ks) (r : Draw) : Near s (enc s r) (liftBit p r.2.1) tol := by
  rw [Near,value,SmudgedRow.encrypt]
  simp only
  rw [show ∀ a b c : R, a+b+c-a-b = c from fun _ _ _ ↦ by abel]
  exact RefreshStep.midpoint (by have := r.2.2.isLt; omega)

theorem decode (hr : SmudgedRow.Ready k) (hq : p = u*v) (hd : 64*(d+1) ≤ v)
    (hv : v = 2*(v/2)) (s : Ks) (r : Draw) :
    top (value s (shrink u v (move (enc s r)))) = r.2.1 := by
  have hp := (bounds k hr).1
  have he := small k hr hq hd
  exact read hq (by omega) hv (he.1.trans_lt he.2) (near_draw k s r)

theorem unique_draw (hr : SmudgedRow.Ready k) (hq : p = u*v) (hd : 64*(d+1) ≤ v)
    (hv : v = 2*(v/2)) (s : Ks) :
    Function.Injective (fun r : Draw ↦ move (enc s r)) := by
  intro r z he
  change move (enc s r) = move (enc s z) at he
  have hb : r.2.1 = z.2.1 := by rw [← decode k hr hq hd hv s r,he,decode k hr hq hd hv s z]
  rcases r with ⟨a,b,i⟩
  rcases z with ⟨a',b',j⟩
  have ha : a = a' := congrArg Prod.fst he
  change b = b' at hb
  subst a' b'
  have h : (i.val:R) = (j.val:R) := by
    have hh := congrArg Prod.snd he
    simpa only [move,SmudgedRow.encrypt,add_left_inj,add_right_inj,sub_left_inj] using hh
  have ht := (SmudgedRow.allowance k hr).2
  have hi := i.isLt
  have hj := j.isLt
  have hg := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : i.val < p),
    ZMod.val_natCast_of_lt (by omega : j.val < p)] at hg
  rw [Fin.ext hg]

theorem density (hr : SmudgedRow.Ready k) (hq : p = u*v) (hd : 64*(d+1) ≤ v)
    (hv : v = 2*(v/2)) (s : Ks) (F : SmallRow → ℝ) (hf : ∀ Z, 0 ≤ F Z) :
    (𝔼 r : Draw, F (shrink u v (move (enc s r)))) ≤ 2 * 𝔼 Z, F Z := by
  have hc : Fintype.card (Row) ≤ 2 * Fintype.card (Draw) := by
    simp only [SmudgedRow.Draw,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card]
    rw [mul_left_comm 2]
    obtain ⟨hp,ht⟩ := bounds k hr
    exact Nat.mul_le_mul_left _ (by omega)
  have h := BitContraction.compare hc _ (unique_draw k hr hq hd hv s)
    (fun X ↦ F (shrink u v X)) (fun _ ↦ hf _)
  rwa [Nat.cast_ofNat,uniform hq F] at h

def Interior (v x : ℕ) := (v ≤ 64*x ∧ 64*x ≤ 31*v) ∨ (33*v ≤ 64*x ∧ 64*x ≤ 63*v)

theorem inside (hr : SmudgedRow.Ready k) (b : Bool) (x : R)
    (h : (mag (x - (liftBit p b + (↑(p/4:ℕ):R)))).natAbs ≤ 15*margin) :
    Interior p x.val := by
  have hp := (bounds k hr).1
  let z := if b then p/2 else 0
  let e := mag (x - (liftBit p b + (↑(p/4:ℕ):R)))
  have he : x = (↑(z+p/4:ℕ):R) + (e:R) := by
    have hz : (z:R) = liftBit p b := by cases b <;> simp [z,liftBit]
    rw [Nat.cast_add,hz,show (e:R) = x - (liftBit p b + (↑(p/4:ℕ):R)) from
      (LatticeCrypto.centeredRepr_intCast _).symm]
    abel
  have hz : z ≤ p/2 := by unfold z; split <;> omega
  change e.natAbs ≤ 15*margin at h
  have hm : 0 < p := NeZero.pos _
  have hx := NandDecrypt.lift_val k x _ e he (by omega) (by omega)
  unfold Interior
  unfold z at hx
  split at hx <;> omega

theorem location (hr : SmudgedRow.Ready k) (hq : p = u*v) (hd : 64*(d+1) ≤ v)
    (s : Ks) (r : Draw) : Interior v (value s (shrink u v (move (enc s r)))).val := by
  let x := value s (shrink u v (move (enc s r)))
  have h := adjusted hq (near_draw k s r)
  rw [Near,inflated hq] at h
  have he := inside k hr r.2.1 (high hq x) (h.trans (small k hr hq hd).1)
  have hl : u*x.val < p := (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos u)).trans_eq hq.symm
  have hx : (high hq x).val = u*x.val := ZMod.val_natCast_of_lt hl
  rw [hx,hq] at he
  unfold Interior at he
  simp only [mul_left_comm 64 u, mul_left_comm 31 u, mul_left_comm 33 u, mul_left_comm 63 u,
    Nat.mul_le_mul_left_iff (NeZero.pos u)] at he
  exact he

end

/-! ## A uniform public query at much lower precision -/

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
local notation "E" => WideCenter.radius k

variable {v : ℕ} [NeZero v]
local notation "SmallRow" => (Fin (aux k) → ZMod v) × ZMod v

variable {l : ℕ}

variable {u : ℕ} [NeZero u]

def feed (hq : p = u*v) (c : Col) (X : Tr) :=
  put k c X (inflate hq (shrink u v (move (row k c X))))

def run (hq : p = u*v) (c : Col) (V : Map) : Map := V ∘ feed k hq c

/-- Only the interior of the two half intervals contributes to the error. -/
noncomputable def loss (hq : p = u*v) (c : Col) (V : Map) (s : Ks) (X : Tr) (Z : SmallRow) : ℝ :=
  if Interior v (value s Z).val then
    BitContraction.missAt k E s (top (value s Z)) (V (put k c X (inflate hq Z)))
  else 0

noncomputable def risk (hq : p = u*v) (c : Col) (V : Map) :=
  𝔼 s : Ks, expectation (trial s) fun X ↦ 𝔼 Z, loss k hq c V s X Z

theorem local_bound (hr : SmudgedRow.Ready k) (hq : p = u*v) (hd : 64*(d+1) ≤ v)
    (hv : v = 2*(v/2)) (c : Col) (V : Map) (s : Ks) (X : Tr) :
    SmudgedRow.errorRate k s (withRow k c X (run k hq c V)) ≤
      2 * 𝔼 Z, loss k hq c V s X Z := by
  refine le_trans ?_ (density k hr hq hd hv s (loss k hq c V s X) ?_)
  · unfold SmudgedRow.errorRate
    refine le_of_eq (expect_congr rfl fun r _ ↦ ?_)
    rw [loss,ite_eq_left (location k hr hq hd s r),decode k hr hq hd hv s r]
    simp only [SmudgedRow.loss,withRow,run,Function.comp_apply,feed,PublicRefresh.read,
      PublicRefresh.write,BitContraction.missAt]
  intro Z
  unfold loss
  split
  · exact (BitContraction.span_miss _ _ _ _ _).1
  exact le_rfl

theorem transfer (hr : SmudgedRow.Ready k) (hq : p = u*v) (hd : 64*(d+1) ≤ v)
    (hv : v = 2*(v/2)) (c : Col) (V : Map) :
    AverageRefresh.risk k c (run k hq c V) ≤ 2 * risk k hq c V := by
  rw [risk,mul_expect]
  refine expect_le_expect fun s _ ↦ ?_
  rw [AverageRefresh.conditional,← expectation_const_mul]
  exact integrate _ (local_bound k hr hq hd hv c V s)

omit [NeZero u] in
theorem keeps (hq : p = u*v) {c : Col} {j : ℕ → Col} {V : Map} (hj : Slots k c j V) :
    Slots k c j (run k hq c V) := by
  refine ⟨hj.apart,hj.distinct,?_⟩
  intro i hi X Y
  simp only [run,Function.comp_apply,feed,RefreshTrace.other k (Ne.symm (hj.apart i)),
    RefreshTrace.commute k (hj.apart i),hj.ignore i hi]

end

end FormalProof4FHE.LWE.GSWOneCircular.CoarseQuery
