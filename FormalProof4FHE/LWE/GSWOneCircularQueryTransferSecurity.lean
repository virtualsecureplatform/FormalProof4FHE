import FormalProof4FHE.LWE.GSWOneCircularQueryKernelComparison

/-! # Full stored security from correlation at a doubly logarithmic query modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QueryTransfer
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
open QueryCharacter (small gain)
open QueryKernel (mask reply sumLow payment)
open LevelUniform (freshGain uniformGain response)

/-! ## First harmonic of a small query in an actual table of helpers -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "Amt" z:arg => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "Ticket" => Fin (aux k) → ZMod (QueryCharacter.quantum k)
local notation "Mask" => Fin (aux k) → ZMod (QueryCharacter.small k)
local notation "Q" => ZMod (QueryCharacter.small k)

def query (A : Mask) (y : Q) : Row := inflate (QueryCharacter.split k) (A,y)

def send (B : Ticket) (Y : Row) :=
  query k (mask (small k) B Y.1) (reply (small k) B Y.2)

def feed (c : Col) (B : Ticket) (X : Tr) :=
  put k c X (send k B (row k c X))

def run (c : Col) (B : Ticket) (V : Map) : Map := V ∘ feed k c B

def change (V : Map) (c : Col) (s : Ks) (X : Tr) (A : Mask) (y z : Q) : ℝ :=
  (LevelUniform.value k V s (put k c X (query k A y)) (put k c X (query k A z)):ℝ)

theorem replace (c : Col) (s : Ks) (X : Tr) (a : A₀) (y : R) :
    response k c y (vary k s c a X) = put k c X ((row k c X).1+a,y) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = c <;> simp [LevelUniform.response,vary,put,h]

theorem phase (c : Col) (s : Ks) (X : Tr) (A : A₀) (y : R) :
    PhaseBatch.phase k s (put k c X (A,y)) c = y-binaryEmbed s ⬝ᵥ A := by
  simp [PhaseBatch.phase,put,vecMul]

theorem fee (B : Ticket) (V : Map) (c : Col) (s : Ks) (X : Tr) (A : A₀) (y z : R) :
    (LevelUniform.value k (run k c B V) s (put k c X (A,y)) (put k c X (A,z)):ℝ) =
      change k V c s X (mask (small k) B A) (reply (small k) B y) (reply (small k) B z) := by
  simp only [change,LevelUniform.value,run,Function.comp_apply,feed,
    PublicRefresh.read,PublicRefresh.write,send]

variable (z : ℕ)

noncomputable def atRow (V : Map) (c : Col) (b : ℂ) (s : Ks) (X : Tr) :=
  𝔼 A : Mask, 𝔼 y : Q, 𝔼 y' : Q,
    payment (Amt z/2) (QueryCharacter.test b (y-binaryEmbed s ⬝ᵥ A)) (change k V c s X A y y')

noncomputable def average (V : Map) (c : Col) (b : ℂ) :=
  𝔼 s : Ks, expectation (fresh s) (atRow k z V c b s)

theorem fix_mask (V : Map) (c : Col) (b : ℂ) (s : Ks) (X : Tr) (B : Ticket) :
    (𝔼 a, freshGain k z (run k c B V) c (QueryCharacter.test b) s (vary k s c a X)) =
      𝔼 A : A₀, 𝔼 y : R, 𝔼 y' : R,
        payment (Amt z/2) (QueryCharacter.test b (y-binaryEmbed s ⬝ᵥ A))
          (change k V c s X (mask (small k) B A) (reply (small k) B y) (reply (small k) B y')) := by
  refine Fintype.expect_equiv (Equiv.addLeft (row k c X).1) _ _ fun a ↦ ?_
  simp only [freshGain,replace,phase,fee,Equiv.coe_addLeft]
  rfl

theorem fixed (V : Map) (c : Col) (b : ℂ) (s : Ks) (X : Tr) :
    (𝔼 B, 𝔼 a, freshGain k z (run k c B V) c (QueryCharacter.test b) s (vary k s c a X)) =
      atRow k z V c (b * gain k) s X := by
  simp only [fix_mask]
  exact QueryKernel.comparison (QueryCharacter.split k) b s (Amt z/2) (change k V c s X)

theorem transfer (V : Map) (c : Col) (b : ℂ) :
    (𝔼 B, uniformGain k z (run k c B V) c (QueryCharacter.test b)) = average k z V c (b*gain k) := by
  rw [average]
  simp only [uniformGain]
  rw [expect_comm]
  refine expect_congr rfl fun s _ ↦ ?_
  have he (B : Ticket) := UniformSignal.averages k s c
    (freshGain k z (run k c B V) c (QueryCharacter.test b) s)
  simp only [he]
  rw [← AverageRefresh.exchange]
  simp only [fixed]

end

/-! ## Fixing a ticket and deriving the full comparison from small queries -/

section

variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

local notation "p₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "r₀" => rounds k
local notation "Ticket" => Fin (aux k) → ZMod (QueryCharacter.quantum k)
local notation "Q" => ZMod (QueryCharacter.small k)

theorem input (c : Col) (B : Ticket) :
    Cost k (fun X ↦ send k B (row k c X)) (adder w + adder w) := by
  have hr := PublicRefresh.read_cost k c
  have hq : p = 2^w := by unfold modulus; rfl
  constructor
  · intro i
    have hh := plus hq (hr.1 i) (constant ((B i).val:R))
    exact (CoarseRefresh.project k rfl rfl (QueryCharacter.joins k)
      (QueryCharacter.split k) hh).budget (by omega)
  have hh := plus hq hr.2 (constant (sumLow p B))
  exact (CoarseRefresh.project k rfl rfl (QueryCharacter.joins k)
    (QueryCharacter.split k) hh).budget (by omega)

theorem build (c : Col) (B : Ticket) {V : Map} (P : Polynomial ℕ) (hs : Cost k V (P.eval k)) :
    Cost k (run k c B V) ((AverageRefresh.work P).eval k) := by
  have h := bundle (PublicRefresh.supply k c (input k c B))
  have hh := PublicRefresh.compose k h hs
  exact ⟨fun i ↦ (hh.1 i).budget (AverageRefresh.budget k P),
    hh.2.budget (AverageRefresh.budget k P)⟩

theorem align (hr : 16 ≤ r₀) (b : ℂ) (hb : ‖b‖ ≤ 1) :
    ∃ a : ℂ, ‖a‖ ≤ 1 ∧ a * gain k = b / (↑(k+1:ℕ):ℂ) := by
  have hl := QueryCharacter.large k hr
  have hx : ‖gain k‖ ≤ 1 := QueryCharacter.norm_factor
  have hg : 1/(↑k+1:ℝ) ≤ ‖gain k‖ :=
    hl.trans (by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) hx)
  have hp : 0 < ‖gain k‖ := lt_of_lt_of_le (by positivity) hg
  refine ⟨b/(↑(k+1:ℕ):ℂ)/gain k,?_,div_mul_cancel₀ _ (norm_pos_iff.mp hp)⟩
  rw [norm_div,norm_div,Complex.norm_natCast,Nat.cast_add,Nat.cast_one,div_le_iff₀ hp,one_mul]
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans hg

variable (z : ℕ)

def Better (m l : ℕ) : Prop :=
  ∃ (c : Col) (V : Map) (b : ℂ), Cost k V m ∧ ‖b‖ ≤ 1 ∧
    p₀^2 ≤ (l:ℝ) * average k z V c (b/(↑(k+1:ℕ):ℂ))

theorem sufficient (hr : 16 ≤ r₀) (P : Polynomial ℕ) {l : ℕ} (h : Better k z (P.eval k) l) :
    LevelUniform.Better k z ((AverageRefresh.work P).eval k) l := by
  obtain ⟨c,V,b,hv,hb,he⟩ := h
  obtain ⟨a,ha,hg⟩ := align k hr b hb
  obtain ⟨hc,hs⟩ := QueryCharacter.weights k hr ha
  rw [← hg,← transfer,mul_expect] at he
  obtain ⟨B,_,ht⟩ := exists_le_of_le_expect univ_nonempty he
  exact ⟨c,_,_,build k c B P hv,hc,hs,ht⟩

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ k in atTop, Better k (Query.depth c k) (P.eval k) (Q.eval k)

theorem programs (h : Programs) : LevelUniform.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨AverageRefresh.work P,Q,?_⟩
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 16)] with k hk hr
  exact sufficient k _ hr P hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelUniform.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.QueryTransfer
