import FormalProof4FHE.LWE.GSWOneCircularLevelBitSecurity
import FormalProof4FHE.LWE.GSWOneCircularHalfErrorSecurity

/-! # A fixed average NAND test on independently encrypted bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshNand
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
open LevelResample (tape reroll run distance)
open RefreshStep (Near liftBit value)
open PublicRefresh (row)
open BitContraction (Coin place place_eq place_injective)

/-! ## Shifting two interval errors inside a larger interval -/

section
variable {q n : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "Body" => Fin n → ZMod q
local notation "mag" => LatticeCrypto.centeredRepr

theorem atom (m : ℕ) (x : R) :
    Pr[= x | UniformInterval.draw q m].toReal =
      𝔼 i : Coin m, if UniformInterval.value q m i = x then (1:ℝ) else 0 := by
  let f := fun y : R ↦ if y = x then (1:ℝ) else 0
  have h : expectation (UniformInterval.draw q m) f =
      Pr[= x | UniformInterval.draw q m].toReal := by simp [expectation,f]
  rw [← h,UniformInterval.draw,map_eq_bind_pure_comp,SeedTransform.bind,
    SquaredBias.expectation_uniform_eq_sum_div,Fintype.expect_eq_sum_div_card]
  simp only [Function.comp_apply,expectation_pure,f,Coin]

theorem shifted (m : ℕ) (v : R) (hv : (mag v).natAbs ≤ m) (x : R) :
    Pr[= x | UniformInterval.draw q m].toReal ≤
      2 * Pr[= v+x | UniformInterval.draw q (2*m)].toReal := by
  let h : (mag v).natAbs + m ≤ 2*m := by omega
  let e := place (2*m) m (mag v) h
  have he (i : Coin m) :
      UniformInterval.value q (2*m) (e i) = v + UniformInterval.value q m i := by
    have h₀ := congrArg (fun z : ℤ ↦ (z:R)) (place_eq h i)
    simpa only [UniformInterval.value,e,Int.cast_sub,Int.cast_add,Int.cast_natCast,
      ← LatticeCrypto.centeredRepr_intCast] using h₀
  let f := fun i : Coin (2*m) ↦ if UniformInterval.value q (2*m) i = v+x then (1:ℝ) else 0
  have hh := BitContraction.compare (m := 2) (by simp [Coin])
    e (place_injective h) f (by intro i; unfold f; split <;> norm_num)
  rw [atom,atom]
  simpa only [f,he,add_right_inj,Nat.cast_ofNat] using hh

def wide (q m : ℕ) [NeZero q] (a b : Fin n) : ProbComp (Fin n → ZMod q) :=
  Fin.mOfFn n fun i ↦ UniformInterval.draw q (if i = a ∨ i = b then 2*m else m)

theorem product (m : ℕ) (a b : Fin n) (hab : a ≠ b)
    (v : Body) (hv : ∀ i, (mag (v i)).natAbs ≤ m)
    (hz : ∀ i, i ≠ a → i ≠ b → v i = 0) (x : Body) :
    Pr[= x | ProbComp.sampleIID n (UniformInterval.draw q m)].toReal ≤
      4 * Pr[= v+x | wide q m a b].toReal := by
  let w := fun (c i : Fin n) ↦ if i = c then (2:ℝ) else 1
  have hw (c : Fin n) : (∏ i, w c i) = 2 := by simp [w]
  simp only [wide,ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod]
  rw [show (4:ℝ) = (∏ i, w a i) * (∏ i, w b i) by rw [hw,hw]; norm_num,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
  intro i _
  by_cases ha : i = a
  · subst i
    simpa [w,hab] using shifted m (v a) (hv a) (x a)
  by_cases hb : i = b
  · subst i
    simpa [w,ha] using shifted m (v b) (hv b) (x b)
  simp [ha,hb,w,hz i ha hb]

theorem cover (m : ℕ) (a b : Fin n) (hab : a ≠ b)
    (v : Body) (hv : ∀ i, (mag (v i)).natAbs ≤ m)
    (hz : ∀ i, i ≠ a → i ≠ b → v i = 0)
    (f : (Body) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (expectation (ProbComp.sampleIID n (UniformInterval.draw q m)) fun x ↦ f (v+x)) ≤
      4 * expectation (wide q m a b) f := by
  unfold expectation
  conv_rhs => rhs; rw [← Equiv.sum_comp (Equiv.addLeft v)]
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [Equiv.coe_addLeft,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (product m a b hab v hv hz x) (hf _)

end

/-! ## A fresh two-input NAND test and translation by earlier ciphertexts -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "Pair" => Bool × Bool
local notation "mag" => LatticeCrypto.centeredRepr

def nand (z : Bool × Bool) : Bool := !(z.1 && z.2)

def Good (s : Ks) (b : Bool) (u : Row) := Near s u (liftBit p b) E

noncomputable def miss (s : Ks) (b : Bool) (u : Row) : ℝ :=
  if Good k s b u then 0 else 1

theorem bounds (s : Ks) (b : Bool) (u : Row) :
    0 ≤ miss k s b u ∧ miss k s b u ≤ 1 := by
  unfold miss
  split <;> norm_num

variable (a b : Fin (Nat.choose (aux k) 2))

def mark (z : Pair) (i : Col) : R :=
  if i = a then liftBit p z.1 else if i = b then liftBit p z.2 else 0

/-- Independent uniform masks. Live columns have twice the helper noise radius. -/
def sample (s : Ks) (z : Pair) : ProbComp Tr := do
  let A ← $ᵗ As
  let f ← wide p E a b
  return draw s (mark k a b z + f) A

noncomputable def localRisk (V : Map) (s : Ks) (z : Pair) :=
  expectation (sample k a b s z) fun X ↦ miss k s (nand z) (V X)

noncomputable def risk (V : Map) := 𝔼 s, 𝔼 z, localRisk k a b V s z

def patch (u v : Row) : Tr :=
  (Matrix.of fun i j ↦ if j = a then u.1 i else if j = b then v.1 i else 0,
    fun j ↦ if j = a then u.2 else if j = b then v.2 else 0)

def drift (s : Ks) (z : Pair) (u v : Row) : Ys :=
  fun j ↦ value s (row k j (patch k a b u v)) - mark k a b z j

theorem patch_at (s : Ks) (z : Pair) (u v : Row) (A : As) (f : Ys) :
    patch k a b u v + draw s f A = draw s
      (mark k a b z + (drift k a b s z u v + f)) ((patch k a b u v).1 + A) := by
  refine Prod.ext rfl ?_
  simp only [Prod.snd_add,FirstMask.draw,vecMul_add]
  funext i
  simp only [Pi.add_apply,drift,PublicRefresh.row,value,vecMul]
  abel

theorem spread (s : Ks) (z : Pair) (u v : Row)
    (hu : Good k s z.1 u) (hv : Good k s z.2 v) :
    (∀ i, (mag (drift k a b s z u v i)).natAbs ≤ E) ∧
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

theorem compare (hab : a ≠ b) (s : Ks) (z : Pair) (u v : Row)
    (hu : Good k s z.1 u) (hv : Good k s z.2 v) (F : Tr → ℝ) (hf : ∀ X, 0 ≤ F X) :
    (expectation (fresh s) fun X ↦ F (patch k a b u v + X)) ≤
      4 * expectation (sample k a b s z) F := by
  obtain ⟨h₁,h₂⟩ := spread k a b s z u v hu hv
  simp only [sample,Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  conv_rhs => rhs; rw [← Fintype.expect_equiv (Equiv.addLeft (patch k a b u v).1)
    (fun A ↦ expectation (wide p E a b) (fun f ↦ F (draw s (mark k a b z + f)
      ((patch k a b u v).1 + A)))) _ (fun _ ↦ rfl)]
  rw [mul_expect]
  refine expect_le_expect fun A _ ↦ ?_
  change (expectation _ fun f ↦ F (patch k a b u v + draw s f A)) ≤ _
  simp only [patch_at k a b s z]
  exact cover E a b hab _ h₁ h₂ (fun f ↦ F (draw s (mark k a b z + f)
    ((patch k a b u v).1 + A))) fun _ ↦ hf _

end

/-! ## Comparing one adaptively chosen pair to the independent bit experiment -/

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
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "Pair" => Bool × Bool

variable (a b : Fin (Nat.choose (aux k) 2))

theorem risk_nonneg (V : Map) (s : Ks) (z : Pair) : 0 ≤ localRisk k a b V s z := by
  rw [localRisk,← expectation_const (sample k a b s z) 0]
  exact integrate _ fun _ ↦ (bounds _ _ _ _).1

noncomputable def allowance (V : Map) :=
  16 * risk k a b V + 2 * LevelResample.price k

noncomputable def per (V : Map) (x : spec) :=
  16 * (𝔼 z, localRisk k a b V x.1 z) + 2 * distance k x.1 x.2

theorem per_nonneg (V : Map) (x : spec) : 0 ≤ per k a b V x := by
  have h : 0 ≤ 𝔼 z, localRisk k a b V x.1 z :=
    expect_nonneg fun z _ ↦ risk_nonneg k a b V x.1 z
  exact add_nonneg (mul_nonneg (by norm_num) h) (mul_nonneg (by norm_num) (tvDist_nonneg _ _))

theorem per_le (hr : 3 ≤ rounds k) (V : Map) :
    expectation (joint k) (per k a b V) ≤ allowance k a b V := by
  unfold per allowance
  rw [expectation_add,expectation_const_mul,expectation_const_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (LevelResample.average k hr) (by norm_num))
  rw [LevelAverage.pair]
  simp only [expectation_const,risk,le_refl]

theorem allowance_nonneg (hr : 3 ≤ rounds k) (V : Map) : 0 ≤ allowance k a b V := by
  refine le_trans ?_ (per_le k a b hr V)
  rw [← expectation_const (joint k) 0]
  exact integrate _ (per_nonneg k a b V)

theorem four (V : Map) (s : Ks) (z : Pair) :
    localRisk k a b V s z ≤ 4 * 𝔼 y, localRisk k a b V s y := by
  rw [Fintype.expect_eq_sum_div_card,show Fintype.card (Pair) = 4 by simp,
    Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact single_le_sum (f := localRisk k a b V s) (fun y _ ↦ risk_nonneg k a b V s y) (mem_univ z)

def applyGate (V : Map) (u v : Map) (T : Tape) (X : Tr) : Row :=
  V (patch k a b (u X) (v X) + reroll k T X)

theorem one (hab : a ≠ b) (V u v : Map) (x : spec) (z : Pair)
    (hu : Good k x.1 z.1 (u x.2)) (hv : Good k x.1 z.2 (v x.2)) :
    (expectation (tape k) fun T ↦
      miss k x.1 (nand z) (applyGate k a b V u v T x.2)) ≤ per k a b V x := by
  let F := fun X : Tr ↦ miss k x.1 (nand z) (V (patch k a b (u x.2) (v x.2) + X))
  have he := abs_expectation_sub_le_two_mul_bound_mul_tvDist (run k x.2) (fresh x.1) F 1
    (fun X ↦ (abs_of_nonneg (bounds _ _ _ _).1).le.trans (bounds _ _ _ _).2)
  have hc := compare k a b hab x.1 z (u x.2) (v x.2) hu hv
    (fun X ↦ miss k x.1 (nand z) (V X)) (fun _ ↦ (bounds _ _ _ _).1)
  have hf : expectation (fresh x.1) F ≤ 16 * 𝔼 y, localRisk k a b V x.1 y := by
    refine hc.trans ?_
    rw [show (16:ℝ) = 4*4 by norm_num,mul_assoc]
    exact mul_le_mul_of_nonneg_left (four k a b V x.1 z) (by norm_num)
  rw [mul_one] at he
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add'.mp (abs_le.mp he).2).trans
    (add_le_add hf le_rfl))
  simp only [run,map_eq_bind_pure_comp,SeedTransform.bind,Function.comp_def,expectation_pure,
    applyGate,F]

end

/-! ## A fixed choice of resampling coins for each additional NAND -/

section

variable (k : ℕ)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "spec" => Bits (aux k) × IntervalTriangle.Table k
local notation "Tape" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2) ×
  (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k)))
local notation "Truth" => Bits (aux k) × IntervalTriangle.Table k → Bool
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)

noncomputable def bad (G : Events) (x : spec) : ℝ := if x ∈ G then 0 else 1

noncomputable def loss (G : Events) := expectation (joint k) (bad k G)

def Matches (G : Events) (f : Truth) (u : Map) :=
  ∀ x ∈ G, Good k x.1 (f x) (u x.2)

theorem loss_univ : loss k Set.univ = 0 := by
  unfold loss bad
  simp [expectation_const]

theorem loss_nonneg (G : Events) : 0 ≤ loss k G := by
  unfold loss
  rw [← expectation_const (joint k) 0]
  apply integrate
  intro x
  unfold bad
  split <;> norm_num

theorem loss_inter (G H : Events) : loss k (G ∩ H) ≤ loss k G + loss k H := by
  unfold loss
  rw [← expectation_add]
  apply integrate
  intro x
  by_cases h : x ∈ G <;> by_cases h' : x ∈ H <;> norm_num [bad,h,h']

theorem restrict {G H : Events} (hs : H ⊆ G) {f : Truth} {u : Map}
    (h : Matches k G f u) : Matches k H f u :=
  fun x hx ↦ h x (hs hx)

variable (a b : Fin (Nat.choose (aux k) 2)) (hab : a ≠ b)
include hab

/-- Input wires and the event of correctness may depend on the whole previous computation. -/
theorem fixed (hr : 3 ≤ rounds k) (V : Map)
    {G : Events} {f g : Truth} {u v : Map}
    (hu : Matches k G f u) (hv : Matches k G g v) :
    ∃ (T : Tape) (H : Events), H ⊆ G ∧ loss k H ≤ loss k G + allowance k a b V ∧
      Matches k H (fun x ↦ nand (f x,g x)) (applyGate k a b V u v T) := by
  let Q := fun (T : Tape) (x : spec) ↦
    Good k x.1 (nand (f x,g x)) (applyGate k a b V u v T x.2)
  let H := fun T ↦ G ∩ {x | Q T x}
  have he (x : spec) : (expectation (tape k) fun T ↦ bad k (H T) x) ≤
      bad k G x + per k a b V x := by
    by_cases hx : x ∈ G
    · have h₁ := one k a b hab V u v x (f x,g x) (hu x hx) (hv x hx)
      simpa only [bad,H,Set.mem_inter_iff,hx,true_and,Set.mem_ofPred,
        Q,miss,↓reduceIte,zero_add] using h₁
    simp only [bad,H,Set.mem_inter_iff,hx,false_and,↓reduceIte,expectation_const]
    exact le_add_of_nonneg_right (per_nonneg k a b V x)
  obtain ⟨T,hT⟩ := LevelAverage.below (tape k) (fun T ↦ loss k (H T))
  refine ⟨T,H T,Set.inter_subset_left,hT.trans ?_,fun _ hx ↦ hx.2⟩
  unfold loss
  rw [swap]
  refine (integrate _ he).trans ?_
  rw [expectation_add]
  exact add_le_add le_rfl (per_le k a b hr V)

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshNand
