import FormalProof4FHE.LWE.GSWOneCircularLayerNandSimulation

/-! # Restarting a growing noise budget in every encrypted halving -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LayerHalve
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux rounds)
open OnePairPhase (Cost)
open FreshNand (loss)
open RefreshStep (Near)
open PublicRefresh (row)
open Finset
open NandWires (RowSize)
open NandWires (gateCost)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LayerNand (Supports levels)
open NandHalve (feed finish correct start launch estimate size)

/-! ## Each halving operation restarts the layer schedule -/

section

variable (k : ℕ)
local notation "t" => (width (FreeSet.index k)/3)
local notation "W" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)
local notation "Pool" => Signals (IntervalTriangle.Table k)
local notation "Q₀" => Polynomial.eval k (IntervalCover.Circuit.Gates.Decode.queryPoly 0)

variable {S T : Signals (IntervalTriangle.Table k)}
variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
local notation "h₀" => (2^(width (FreeSet.index k)-3) : ℕ)
local notation "S₀" => adder (width (FreeSet.index k))
local notation "S₁" => scaleCost (width (FreeSet.index k))
local notation "calls" => LayerNand.calls k
noncomputable def stage (P : Polynomial ℕ) :=
  Q₀ * S₀ + LayerNand.work k P + Q₀ * (S₁ + S₀)

theorem single (hr : SmudgedRow.Ready k) (hs : W ⊆ S)
    (a : Col) (hr' : 3 ≤ rounds k) (P : Polynomial ℕ) (e : ℕ → ℕ) (δ : ℝ)
    (hc : Supports k P e (levels k) δ) (hend : e (levels k) ≤ E)
    {u : Map} (hu : RowSize k S u 0) (G : Events) :
    ∃ (T : Pool) (H : Events) (v : Map), S ⊆ T ∧ H ⊆ G ∧ Builds S T (stage k P) ∧
      loss k H ≤ loss k G + (↑calls:ℝ)*δ ∧ RowSize k T v 0 ∧
      ∀ z ∈ H, ∀ x : ℕ, x ≤ 2*h₀ → Near z.1 (u z.2) (2*(x:R)) (4*E) →
        Near z.1 (v z.2) (x:R) (4*E) := by
  obtain ⟨Y,hy,h₁,hp⟩ := NandWires.store k hs a (feed k hu)
  obtain ⟨M,F,v,hm,hf,h₂,he,hv,hd⟩ :=
    LayerNand.evaluate k P e δ hr hr' hc hend (hs.trans hy) a hp G
  have hw := hy.trans hm
  obtain ⟨T,ht,h₃,hu'⟩ := NandWires.store k (hs.trans hw) a
    (finish k (NandWires.mono k hw hu) hv)
  refine ⟨T,F,_,hw.trans ht,hf,(h₁.series h₂).series h₃,he,hu',?_⟩
  exact fun z hz ↦ correct k hr z.1 (u z.2) (v z.2) (hd z hz)

theorem repeated (hr : SmudgedRow.Ready k) (hs : W ⊆ S)
    (a : Col) (hr' : 3 ≤ rounds k) (P : Polynomial ℕ) (e : ℕ → ℕ) (δ : ℝ)
    (hc : Supports k P e (levels k) δ) (hend : e (levels k) ≤ E)
    {u : Map} (hu : RowSize k S u 0) (G : Events) (r : ℕ) :
    ∃ (T : Pool) (H : Events) (v : Map), S ⊆ T ∧ H ⊆ G ∧ Builds S T (r * stage k P) ∧
      loss k H ≤ loss k G + ((r*calls:ℕ):ℝ)*δ ∧ RowSize k T v 0 ∧
      ∀ z ∈ H, ∀ x : ℕ, 2^r*x ≤ 4*h₀ → Near z.1 (u z.2) ↑(2^r*x:ℕ) (4*E) →
        Near z.1 (v z.2) (x:R) (4*E) := by
  induction r generalizing S G u with
  | zero =>
    rw [zero_mul]
    refine ⟨S,G,u,Set.Subset.rfl,Set.Subset.rfl,.wires Set.Subset.rfl,by simp,hu,?_⟩
    intro z _ x _ hx
    simpa using hx
  | succ r ih =>
    obtain ⟨Y,F,y,hY,hF,hy,he,ht,hp⟩ := single k hr hs a hr' P e δ hc hend hu G
    obtain ⟨T,H,v,hT,hH,hv,hl,hm,h₁⟩ := ih (hs.trans hY) ht F
    rw [Nat.succ_mul,add_comm (r * _),Nat.succ_mul,add_comm (r * _),Nat.cast_add,
      add_mul,← add_assoc]
    refine ⟨T,H,v,hY.trans hT,hH.trans hF,hy.series hv,hl.trans (add_le_add he le_rfl),hm,?_⟩
    intro z hz x hx hx'
    rw [pow_succ',mul_assoc] at hx hx'
    rw [Nat.cast_mul,Nat.cast_ofNat] at hx'
    exact h₁ z hz x (by omega) (hp z (hH hz) (2^r*x) (by omega) hx')

noncomputable def callsTotal := t * calls

theorem parity (hr : SmudgedRow.Ready k) (i j : I)
    (a : Col) (hr' : 3 ≤ rounds k) (P : Polynomial ℕ) (e : ℕ → ℕ) (δ : ℝ)
    (hc : Supports k P e (levels k) δ) (hend : e (levels k) ≤ E) :
    ∃ (v : Map) (H : Events), Cost k v (t * stage k P) ∧
      loss k H ≤ (callsTotal k:ℝ)*δ ∧
      ∀ z ∈ H, Near z.1 (v z.2) (BitScale.result k (z.1 i ^^ z.1 j)) (4*E) := by
  have hu : RowSize k W (fun _ ↦ start k i j) 0 := ⟨fun _ ↦ constant _,constant _⟩
  obtain ⟨T,H,v,_,_,ht,he,hv,hp⟩ := repeated k hr (Set.Subset.refl W)
    a hr' P e δ hc hend hu Set.univ t
  have hc' := NandWires.chain k ht hv
  rw [add_zero] at hc'
  rw [FreshNand.loss_univ,zero_add] at he
  refine ⟨v,H,hc',he,?_⟩
  intro z hz
  have hx := hp z hz _ (RefreshStep.scaled k hr.toReady (z.1 i ^^ z.1 j)).1 (launch k hr i j z.1)
  rwa [RefreshStep.weight_cast] at hx

end

/-! ## A polynomial-size product row with failure proportional to the number of gates -/

section

variable (k : ℕ)
local notation "t" => (width (FreeSet.index k)/3)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "E" => WideCenter.radius k

variable {S T : Signals (IntervalTriangle.Table k)}
variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
local notation "S₀" => adder (width (FreeSet.index k))
local notation "S₁" => scaleCost (width (FreeSet.index k))
local notation "calls" => LayerNand.calls k

noncomputable def price (P : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.X+1)^2 * (queryPoly 0 * LevelAverage.price +
    (queryPoly 0 * BinaryGate.work 0 +
      12 * (40 * Tangent.Clique.Direct.Flip.Original.size ^ 2) * gateCost P) +
    queryPoly 0 * BinaryGate.work 0)

theorem budget (P : Polynomial ℕ) : t * stage k P ≤ (price P).eval k := by
  have ht : t ≤ (k+1)^2 := (Nat.div_le_self _ _).trans (IntervalTriangle.widths k).2.2
  have hs : S₁ + S₀ ≤ (BinaryGate.work 0).eval k := by
    have he := BinaryGate.budget k 0
    omega
  simp only [stage,LayerNand.work,LayerNand.calls,ShallowPhase.publicGates,ShallowPhase.gates,
    price,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X,
    Tangent.Clique.Direct.Flip.Original.size_eq]
  have hu := LevelAverage.price_bound k
  have hd := IntervalTriangle.room k
  gcongr

theorem result (hr : SmudgedRow.Ready k) (i j : I)
    (a : Col) (hr' : 3 ≤ rounds k) (P : Polynomial ℕ) (e : ℕ → ℕ) (δ : ℝ)
    (hc : Supports k P e (levels k) δ) (hend : e (levels k) ≤ E) :
    ∃ u, Cost k u ((BinaryGate.work (price P)).eval k) ∧
      OnePairPhase.error k i j u ≤ (callsTotal k:ℝ)*δ := by
  obtain ⟨v,H,hv,he,hm⟩ := parity k hr i j a hr' P e δ hc hend
  have hl := budget k P
  exact ⟨_,size k i j (price P) (v := v) ⟨fun l ↦ (hv.1 l).budget hl,hv.2.budget hl⟩,
    (estimate k hr i j v H hm).trans he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.LayerHalve
