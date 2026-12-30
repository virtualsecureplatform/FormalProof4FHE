import FormalProof4FHE.LWE.GSWOneCircularUniformMomentBound

/-! # Full stored security from approximate encrypted signs on uniform queries -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformMoment
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open FreeSet (aux rounds)
open OnePairPhase (Cost)
open PublicRefresh (row put)
open BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open CoarseQuery (inflate)
open RefreshTrace (vary)
open UniformSignal (Fits ask joint)

/-! ## The circuit input has the required law for both moments -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "mag" => LatticeCrypto.centeredRepr
variable {v : ℕ} [NeZero v]
local notation "SmallRow" => (Fin (aux k) → ZMod v) × ZMod v
variable {u : ℕ} [NeZero u]
variable {m : ℕ}
local notation "φ" => BinaryGate.phase k
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "spin" => Fin (modulus (FreeSet.index k)/2)

def supply (hp : p = u*v) (c : Col) (r : spin) (X : Tr) :=
  put k c X (inflate hp (ask k u v (UniformSignal.translate k r (row k c X))))

def run (hp : p = u*v) (c : Col) (V : Map) (r : spin) : Map := V ∘ supply k hp c r

def lift (hp : p = u*v) (c : Col) (V : Map) (s : Ks) (_ : Bool) (X : Tr) (r : spin) :=
  mag (φ s (run k hp c V r X))

def prediction (hp : p = u*v) (c : Col) (V : Map) (s : Ks) (X : Tr) (Z : SmallRow) : ℝ :=
  (mag (φ s (V (put k c X (inflate hp Z)))):ℝ)

omit [NeZero u] in
theorem valid (hp : p = u*v) (c : Col) (V : Map) (s : Ks) (b : Bool) (X : Tr) (r : spin) :
    φ s (run k hp c V r X) = (lift k hp c V s b X r:R) :=
  LatticeCrypto.centeredRepr_intCast _

omit [NeZero u] in
theorem bounded (hp : p = u*v) (c : Col) (V : Map) (s : Ks) (b : Bool) (X : Tr) (r : spin) :
    |(lift k hp c V s b X r:ℝ)| ≤ (p:ℝ) := by
  have hh := (LatticeCrypto.centeredRepr_abs_le (φ s (run k hp c V r X))).trans (Nat.div_le_self _ _)
  have he : |lift k hp c V s b X r| ≤ (p:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hh
  exact_mod_cast he

variable [NeZero (modulus (FreeSet.index k)/2)]

omit [NeZero u] in
theorem law (hp : p = u*v) (c : Col) (V : Map) (H : Bool → ℝ → ℝ) :
    LevelBit.experiment k {c} (fun s b X ↦ expectation ($ᵗ spin) fun r ↦
      H b (lift k hp c V s b X r:ℝ)) =
      joint k u c (fun s X b Z ↦ H b (prediction k hp c V s X Z)) := by
  unfold LevelBit.experiment joint
  refine expect_congr rfl fun s _ ↦ ?_
  rw [← AverageRefresh.exchange,UniformSignal.averages k s c]
  refine congrArg (expectation (fresh s)) (funext fun X ↦ ?_)
  refine expect_congr rfl fun a _ ↦ expect_congr rfl fun b _ ↦ ?_
  simp only [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine expect_congr rfl fun r _ ↦ ?_
  simp only [lift,run,Function.comp_apply,supply,UniformSignal.read,PublicRefresh.erase,prediction]
  rw [vary,PublicRefresh.write]

omit [NeZero u] in
theorem signal (hp : p = u*v) (c : Col) (V : Map) :
    LevelBit.signal k ($ᵗ spin) (lift k hp c V) {c} = mean k u c (prediction k hp c V) :=
  law k hp c V (fun b x ↦ (LevelAmplitude.sign b:ℝ)*x)

theorem second (h : Fits k u v m) (c : Col) (V : Map) :
    LevelBit.energy k ($ᵗ spin) (lift k h.exact c V) {c} = energy k (prediction k h.exact c V) := by
  refine (law k h.exact c V (fun _ x ↦ x^2)).trans ?_
  exact UniformSignal.marginal k h c (fun s X Z ↦ (prediction k h.exact c V s X Z)^2)

end

/-! ## The stored game from a constant relative mean square error -/

section

variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
variable {v : ℕ} [NeZero v]
variable {l : ℕ}
variable {u : ℕ} [NeZero u]

local notation "spin" => Fin (modulus (FreeSet.index k)/2)
local notation "Amt" z:arg => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
variable {j : ℕ}

theorem input (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l) (hp : p = u*v) (c : Col) (r : spin) :
    Cost k (fun X ↦ inflate hp (ask k u v (UniformSignal.translate k r (row k c X))))
      (adder w + adder w) := by
  have hr := PublicRefresh.read_cost k c
  have hq : p = 2^w := by unfold modulus; rfl
  constructor
  · intro i
    have hh := plus hq (hr.1 i) (constant (↑(u/2:ℕ):R))
    exact (CoarseRefresh.project k hu hv hw hp hh).budget (by omega)
  have hh := plus hq hr.2 (constant (r.val:R))
  exact (CoarseRefresh.project k hu hv hw hp hh).budget (by omega)

theorem build (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l) (hp : p = u*v)
    (c : Col) (r : spin) {V : Map} (P : Polynomial ℕ) (hs : Cost k V (P.eval k)) :
    Cost k (run k hp c V r) ((AverageRefresh.work P).eval k) := by
  have h := bundle (PublicRefresh.supply k c (input k hu hv hw hp c r))
  have hh := PublicRefresh.compose k h hs
  exact ⟨fun i ↦ (hh.1 i).budget (AverageRefresh.budget k P),
    hh.2.budget (AverageRefresh.budget k P)⟩

/-- Only a constant relative mean square bound on a uniform independent query is needed. -/
def Accurate (z r : ℕ) :=
  ∃ (c : Col) (V : Map), Cost k V r ∧ 4*UniformSignal.observe k
    (lossAt k (Amt z) (prediction k (UniformSignal.split k) c V)) ≤ (Amt z)^2

theorem sufficient (hr : 16 ≤ rounds k) (P : Polynomial ℕ) (z : ℕ)
    (ha : Accurate k z (P.eval k)) : LevelBit.Weak k z ((AverageRefresh.work P).eval k) := by
  obtain ⟨c,V,hv,he⟩ := ha
  have hf := UniformSignal.fits k hr
  have hp := hf.divides
  have hp₀ := NeZero.pos p
  let : NeZero (p/2) := ⟨by omega⟩
  refine ⟨{c},spin,inferInstance,$ᵗ spin,run k hf.exact c V,lift k hf.exact c V,
    fun r ↦ build k rfl rfl (UniformSignal.joins k) hf.exact c r P hv,
    valid k hf.exact c V,bounded k hf.exact c V,?_,?_⟩
  · rw [signal]
    exact lower k hf c _ (Amt z) (by positivity) he
  rw [second k hf]
  exact upper k _ (Amt z) he

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P : Polynomial ℕ, ∀ᶠ k in atTop, Accurate k (Query.depth c k) (P.eval k)

theorem programs (h : Programs) : LevelBit.Programs := by
  intro c
  obtain ⟨P,hp⟩ := h c
  refine ⟨AverageRefresh.work P,?_⟩
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 16)] with k hk hr
  exact sufficient k hr P _ hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelBit.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.UniformMoment
