import FormalProof4FHE.LWE.GSWOneCircularShallowPhaseDecision

/-! # Resampling one encrypted NAND with a variable noise budget -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GateResample
open OracleComp Matrix Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.Padding
open FreeSet (aux rounds)
open FirstMask (draw)
open Mini.Remix.Roll.Wet (swap)
open UniversalShuffle (integrate)
open LevelAverage (joint)
open LevelResample (reroll)
open RefreshStep (Near liftBit value)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open Recycle (rows encode mix mix_bound encode_mix)
open FreshNand (nand loss bad patch mark drift patch_at applyGate)

/-! ## Resampling with independent interval radii on the same table -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "J" => FreeSet.index k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "errors" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Tape" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2) ×
  (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k)))
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Masks" => Recycle.Table (Recycle.Vec (modulus (FreeSet.index k)) (aux k))
  (Nat.choose (aux k) 2)

local notation "Coins" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)

variable (r : Fin (Nat.choose (aux k) 2) → ℕ) (m : ℕ)

def batch := Fin.mOfFn n fun i ↦ UniformInterval.draw p (r i)

def tape : ProbComp Tape := do
  let c ← $ᵗ Coins
  let v ← batch k r
  return (c,v)

def run (X : Tr) := (fun T ↦ reroll k T X) <$> tape k r

def ideal (s : Ks) (A : Masks) : ProbComp Tr :=
  encode (binaryEmbed s) A <$> batch k r

def fresh (s : Ks) : ProbComp Tr := do
  let A ← $ᵗ As
  let f ← batch k r
  return draw s f A

theorem uniform (s : Ks) :
    evalDist (($ᵗ Masks) >>= ideal k r s) = evalDist (fresh k r s) := by
  unfold ideal fresh
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  exact evalDist_bind_bijective_uniform_cross rows rows.bijective
    (fun A ↦ batch k r >>= fun f ↦ pure (draw s f A))

noncomputable def fee := (n:ℝ) * (((n*B:ℕ):ℝ) / (2*(m:ℝ)+1))

theorem add_bound (hm : ∀ i, m ≤ r i) (v : Ys) (hv : ∀ i, (mag (v i)).natAbs ≤ n*B) :
    tvDist ((fun f ↦ v + f) <$> batch k r) (batch k r) ≤ fee k m := by
  let dist := fun i ↦ UniformInterval.draw p (r i)
  change tvDist ((fun f i ↦ v i + f i) <$> Fin.mOfFn n dist) (Fin.mOfFn n dist) ≤ _
  rw [FiniteProduct.map_fin_mOfFn n dist (fun i y ↦ v i + y)]
  refine (FiniteProduct.tvDist_fin_mOfFn_le_sum _ _ _).trans ?_
  have he (i : Col) :
      FiniteProduct.addShiftDistance (dist i) (v i) ≤ ((n*B:ℕ):ℝ) / (2*(m:ℝ)+1) := by
    refine (UniformInterval.shift_le_centered _ _ _).trans ?_
    gcongr
    · exact hv i
    exact hm i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,fee] using!
    Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i

theorem fixed (s : Ks) (A : Masks) (f : Ys) (c : Coins)
    (hm : ∀ i, m ≤ r i) (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    tvDist ((fun v ↦ reroll k (c,v) (encode (binaryEmbed s) A f)) <$> batch k r)
      (ideal k r s (mix A c)) ≤ fee k m := by
  refine le_trans ?_ (add_bound k r m hm (mix f c) (mix_bound f B hf c))
  refine le_trans (le_of_eq ?_) (tvDist_map_le (encode (binaryEmbed s) (mix A c)) _ _)
  simp only [ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc]
  congr 2
  funext v
  rw [reroll,encode_mix]
  simp [encode,Recycle.batch,add_assoc]

theorem compare (s : Ks) (A : Masks) (f : Ys)
    (hm : ∀ i, m ≤ r i) (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    tvDist (run k r (encode (binaryEmbed s) A f)) (fresh k r s) ≤
      fee k m + RecycleVariance.error n A := by
  let T := ($ᵗ Coins) >>= fun c ↦ ideal k r s (mix A c)
  refine (tvDist_triangle _ T _).trans (add_le_add ?_ ?_)
  · have he : run k r (encode (binaryEmbed s) A f) = ($ᵗ Coins) >>= fun c ↦
        (fun v ↦ reroll k (c,v) (encode (binaryEmbed s) A f)) <$> batch k r := by
      simp only [run,tape,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
    rw [he]
    exact tvDist_bind_left_le_const' _ _ _ _ fun c ↦ fixed k r m s A f c hm hf
  have h := (tvDist_bind_right_le (ideal k r s) _ _).trans
    (RecycleVariance.tv (m := n) A)
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind] at h
  unfold tvDist
  rw [← uniform]
  exact h

noncomputable def price := fee k m + (n:ℝ)*(1/2:ℝ)^w

noncomputable def distance (s : Ks) (X : Tr) := tvDist (run k r X) (fresh k r s)

theorem real (hm : ∀ i, m ≤ r i) (hr : 3 ≤ rounds k) (s : Ks) :
    expectation (trial s) (distance k r s) ≤ price k m := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine le_trans (b := 𝔼 A : Masks, (fee k m + RecycleVariance.error n A)) ?_ ?_
  · refine le_trans (b := 𝔼 A : Masks, expectation errors fun f ↦
      distance k r s (encode (binaryEmbed s) A f)) (le_of_eq ?_) ?_
    · exact Fintype.expect_equiv rows.symm _ _ (fun _ ↦ rfl)
    refine Finset.expect_le_expect fun A _ ↦ ?_
    rw [← expectation_const errors (fee k m + RecycleVariance.error n A)]
    exact Mini.Remix.Roll.Wet.supported _ fun f hf ↦ compare k r m s A f hm fun j ↦
      narrow_support_bound J (f j) (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf j)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (LevelResample.leftover k hr)

theorem average (hm : ∀ i, m ≤ r i) (hr : 3 ≤ rounds k) :
    (expectation (joint k) fun x ↦ distance k r x.1 x.2) ≤ price k m := by
  rw [LevelAverage.pair]
  exact (Finset.expect_le_expect fun s _ ↦ real k r m hm hr s).trans_eq
    (Finset.expect_const Finset.univ_nonempty _)

end

/-! ## Translating two earlier rows into an ordinary fresh-input test -/

section
variable {q n : ℕ} [NeZero q]
local notation "Body" => Fin n → ZMod q
local notation "mag" => LatticeCrypto.centeredRepr

def drawErrors (q m h : ℕ) [NeZero q] (a b : Fin n) : ProbComp (Fin n → ZMod q) :=
  Fin.mOfFn n fun i ↦ UniformInterval.draw q (if i = a ∨ i = b then m else h)

theorem product (m h : ℕ) (a b : Fin n) (hab : a ≠ b)
    (v : Body) (hv : ∀ i, (mag (v i)).natAbs ≤ m)
    (hz : ∀ i, i ≠ a → i ≠ b → v i = 0) (x : Body) :
    Pr[= x | drawErrors q m h a b].toReal ≤
      4 * Pr[= v+x | drawErrors q (2*m) h a b].toReal := by
  let w := fun (c i : Fin n) ↦ if i = c then (2:ℝ) else 1
  have hw (c : Fin n) : (∏ i, w c i) = 2 := by simp [w]
  simp only [drawErrors,FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod]
  rw [show (4:ℝ) = (∏ i, w a i) * (∏ i, w b i) by rw [hw,hw]; norm_num,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
  intro i _
  by_cases ha : i = a
  · subst i
    simpa [w,hab] using FreshNand.shifted m (v a) (hv a) (x a)
  by_cases hb : i = b
  · subst i
    simpa [w,ha] using FreshNand.shifted m (v b) (hv b) (x b)
  simp [ha,hb,w,hz i ha hb]

theorem cover (m h : ℕ) (a b : Fin n) (hab : a ≠ b)
    (v : Body) (hv : ∀ i, (mag (v i)).natAbs ≤ m)
    (hz : ∀ i, i ≠ a → i ≠ b → v i = 0)
    (f : (Body) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (expectation (drawErrors q m h a b) fun x ↦ f (v+x)) ≤
      4 * expectation (drawErrors q (2*m) h a b) f := by
  unfold expectation
  conv_rhs => rhs; rw [← Equiv.sum_comp (Equiv.addLeft v)]
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [Equiv.coe_addLeft,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (product m h a b hab v hv hz x) (hf _)

end

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => IntervalTriangle.Table k
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Pair" => Bool × Bool
local notation "mag" => LatticeCrypto.centeredRepr


variable (a b : Fin (Nat.choose (aux k) 2)) (m h : ℕ)

def Good (s : Ks) (y : Bool) (u : Row) := Near s u (liftBit p y) m

def inputs (i : Col) := if i = a ∨ i = b then m else h

/-- The two messages have radius m and all zero encryptions have radius h. -/
def sample (s : Ks) (z : Pair) : ProbComp Tr := do
  let A ← $ᵗ As
  let f ← drawErrors p m h a b
  return draw s (mark k a b z + f) A

theorem spread (s : Ks) (z : Pair) (u v : Row)
    (hu : Good k m s z.1 u) (hv : Good k m s z.2 v) :
    (∀ i, (mag (drift k a b s z u v i)).natAbs ≤ m) ∧
    ∀ i, i ≠ a → i ≠ b → drift k a b s z u v i = 0 := by
  have he (i : Col) (ha : i ≠ a) (hb : i ≠ b) : drift k a b s z u v i = 0 := by
    simp [drift,PublicRefresh.row,patch,value,mark,ha,hb,show (fun _ : I ↦ (0:R)) = 0 from rfl]
  refine ⟨fun i ↦ ?_,he⟩
  by_cases ha : i = a
  · simpa only [Good,Near,drift,PublicRefresh.row,patch,Matrix.of_apply,ha,↓reduceIte,mark] using hu
  by_cases hb : i = b
  · subst i
    simpa only [Good,Near,drift,PublicRefresh.row,patch,Matrix.of_apply,ite_eq_right ha,
      ↓reduceIte,mark] using hv
  rw [he i ha hb,← Nat.cast_zero]
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)

theorem overlay (hab : a ≠ b) (s : Ks) (z : Pair) (u v : Row)
    (hu : Good k m s z.1 u) (hv : Good k m s z.2 v) (F : Tr → ℝ) (hf : ∀ X, 0 ≤ F X) :
    (expectation (fresh k (inputs k a b m h) s) fun X ↦ F (patch k a b u v + X)) ≤
      4 * expectation (sample k a b (2*m) h s z) F := by
  obtain ⟨h₁,h₂⟩ := spread k a b m s z u v hu hv
  simp only [sample,fresh,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  conv_rhs => rhs; rw [← Fintype.expect_equiv (Equiv.addLeft (patch k a b u v).1)
    (fun A ↦ expectation (drawErrors p (2*m) h a b) (fun f ↦ F (draw s (mark k a b z + f)
      ((patch k a b u v).1 + A)))) _ (fun _ ↦ rfl)]
  rw [mul_expect]
  refine expect_le_expect fun A _ ↦ ?_
  change (expectation _ fun f ↦ F (patch k a b u v + draw s f A)) ≤ _
  simp only [patch_at k a b s z]
  exact cover m h a b hab _ h₁ h₂ (fun f ↦ F (draw s (mark k a b z + f)
    ((patch k a b u v).1 + A))) fun _ ↦ hf _

end

/-! ## Average failure for an encrypted gate with different input and output tolerances -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "spec" => Bits (aux k) × IntervalTriangle.Table k
local notation "Tape" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2) ×
  (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k)))
local notation "Pair" => Bool × Bool
local notation "Truth" => Bits (aux k) × IntervalTriangle.Table k → Bool
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)


variable (a b : Fin (Nat.choose (aux k) 2)) (m h e j : ℕ)

noncomputable def miss (s : Ks) (b : Bool) (u : Row) : ℝ :=
  if Good k e s b u then 0 else 1

theorem bounds (s : Ks) (b : Bool) (u : Row) :
    0 ≤ miss k e s b u ∧ miss k e s b u ≤ 1 := by
  unfold miss
  split <;> norm_num

noncomputable def localRisk (V : Map) (s : Ks) (z : Pair) :=
  expectation (sample k a b m h s z) fun X ↦ miss k e s (nand z) (V X)

noncomputable def risk (V : Map) := 𝔼 s, 𝔼 z, localRisk k a b m h e V s z

theorem risk_nonneg (V : Map) (s : Ks) (z : Pair) : 0 ≤ localRisk k a b (2*m) h e V s z := by
  rw [localRisk,← expectation_const (sample k a b (2*m) h s z) 0]
  exact integrate _ fun _ ↦ (bounds _ _ _ _ _).1

noncomputable def allowance (V : Map) :=
  16 * risk k a b (2*m) h e V + 2 * price k j

noncomputable def per (V : Map) (x : spec) :=
  16 * (𝔼 z, localRisk k a b (2*m) h e V x.1 z) + 2 * distance k (inputs k a b m h) x.1 x.2

theorem per_nonneg (V : Map) (x : spec) : 0 ≤ per k a b m h e V x := by
  have h : 0 ≤ 𝔼 z, localRisk k a b (2*m) h e V x.1 z :=
    expect_nonneg fun z _ ↦ risk_nonneg k a b m h e V x.1 z
  exact add_nonneg (mul_nonneg (by norm_num) h) (mul_nonneg (by norm_num) (tvDist_nonneg _ _))

theorem per_le (hm : j ≤ m) (hh : j ≤ h) (hr : 3 ≤ rounds k) (V : Map) :
    expectation (joint k) (per k a b m h e V) ≤ allowance k a b m h e j V := by
  unfold per allowance
  rw [expectation_add,expectation_const_mul,expectation_const_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (average k (inputs k a b m h) j
    (by intro i; unfold inputs; split <;> assumption) hr) (by norm_num))
  rw [LevelAverage.pair]
  simp only [expectation_const,risk,le_refl]

theorem allowance_nonneg (hm : j ≤ m) (hh : j ≤ h) (hr : 3 ≤ rounds k) (V : Map) :
    0 ≤ allowance k a b m h e j V := by
  refine le_trans ?_ (per_le k a b m h e j hm hh hr V)
  rw [← expectation_const (joint k) 0]
  exact integrate _ (per_nonneg k a b m h e V)

theorem four (V : Map) (s : Ks) (z : Pair) :
    localRisk k a b (2*m) h e V s z ≤ 4 * 𝔼 y, localRisk k a b (2*m) h e V s y := by
  rw [Fintype.expect_eq_sum_div_card,show Fintype.card (Pair) = 4 by simp,
    Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact single_le_sum (f := localRisk k a b (2*m) h e V s)
    (fun y _ ↦ risk_nonneg k a b m h e V s y) (mem_univ z)

theorem one (hab : a ≠ b) (V u v : Map) (x : spec) (z : Pair)
    (hu : Good k m x.1 z.1 (u x.2)) (hv : Good k m x.1 z.2 (v x.2)) :
    (expectation (tape k (inputs k a b m h)) fun T ↦
      miss k e x.1 (nand z) (applyGate k a b V u v T x.2)) ≤ per k a b m h e V x := by
  let F := fun X : Tr ↦ miss k e x.1 (nand z) (V (patch k a b (u x.2) (v x.2) + X))
  have he := abs_expectation_sub_le_two_mul_bound_mul_tvDist
    (run k (inputs k a b m h) x.2) (fresh k (inputs k a b m h) x.1) F 1
    (fun X ↦ (abs_of_nonneg (bounds _ _ _ _ _).1).le.trans (bounds _ _ _ _ _).2)
  have hc := overlay k a b m h hab x.1 z (u x.2) (v x.2) hu hv
    (fun X ↦ miss k e x.1 (nand z) (V X)) (fun _ ↦ (bounds _ _ _ _ _).1)
  have hf : expectation (fresh k (inputs k a b m h) x.1) F ≤
      16 * 𝔼 y, localRisk k a b (2*m) h e V x.1 y := by
    refine hc.trans ?_
    rw [show (16:ℝ) = 4*4 by norm_num,mul_assoc]
    exact mul_le_mul_of_nonneg_left (four k a b m h e V x.1 z) (by norm_num)
  rw [mul_one] at he
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add'.mp (abs_le.mp he).2).trans
    (add_le_add hf le_rfl))
  simp only [run,map_eq_bind_pure_comp,SeedTransform.bind,Function.comp_def,expectation_pure,
    applyGate,F]

def Matches (G : Events) (f : Truth) (u : Map) :=
  ∀ x ∈ G, Good k m x.1 (f x) (u x.2)

variable (hab : a ≠ b)
include hab

/-- Input wires and the event of correctness may depend on the whole previous computation. -/
theorem fixedGate (hm : j ≤ m) (hh : j ≤ h) (hr : 3 ≤ rounds k) (V : Map)
    {G : Events} {f g : Truth} {u v : Map}
    (hu : Matches k m G f u) (hv : Matches k m G g v) :
    ∃ (T : Tape) (H : Events), H ⊆ G ∧ loss k H ≤ loss k G + allowance k a b m h e j V ∧
      Matches k e H (fun x ↦ nand (f x,g x)) (applyGate k a b V u v T) := by
  let Q := fun (T : Tape) (x : spec) ↦
    Good k e x.1 (nand (f x,g x)) (applyGate k a b V u v T x.2)
  let H := fun T ↦ G ∩ {x | Q T x}
  have he (x : spec) : (expectation (tape k (inputs k a b m h)) fun T ↦ bad k (H T) x) ≤
      bad k G x + per k a b m h e V x := by
    by_cases hx : x ∈ G
    · have h₁ := one k a b m h e hab V u v x (f x,g x) (hu x hx) (hv x hx)
      simpa only [bad,H,Set.mem_inter_iff,hx,true_and,Set.mem_ofPred,
        Q,miss,↓reduceIte,zero_add] using h₁
    simp only [bad,H,Set.mem_inter_iff,hx,false_and,↓reduceIte,expectation_const]
    exact le_add_of_nonneg_right (per_nonneg k a b m h e V x)
  obtain ⟨T,hT⟩ := LevelAverage.below (tape k (inputs k a b m h)) (fun T ↦ loss k (H T))
  refine ⟨T,H T,Set.inter_subset_left,hT.trans ?_,fun _ hx ↦ hx.2⟩
  unfold loss
  rw [swap]
  refine (integrate _ he).trans ?_
  rw [expectation_add]
  exact add_le_add le_rfl (per_le k a b m h e j hm hh hr V)

end

end FormalProof4FHE.LWE.GSWOneCircular.GateResample
