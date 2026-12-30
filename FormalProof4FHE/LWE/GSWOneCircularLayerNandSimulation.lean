import FormalProof4FHE.LWE.GSWOneCircularGateResampleEstimate

/-! # Encrypted Boolean evaluation with a distinct tolerance for each layer -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LayerNand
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
open RefreshStep (Near liftBit value)
open Finset
open NandWires (Nands RowSize gateCost)
open GateResample (Matches Good allowance)
open Shallow (Program)
open NandDecrypt (available)

/-! ## Composition with a layer-dependent error tolerance -/

section

variable (k : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)
local notation "Pool" => Signals (IntervalTriangle.Table k)
local notation "Statements" => Signals (Bits (aux k) × IntervalTriangle.Table k)

variable {S T : Signals (IntervalTriangle.Table k)}

variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
    {U U' U₁ U₂ : Signals (Bits (aux k) × IntervalTriangle.Table k)}
variable {i j l m h a b : ℕ}

variable (P : Polynomial ℕ) (e : ℕ → ℕ) (L : ℕ) (δ : ℝ)

/-- A different fixed public evaluator may be used at each layer. -/
def Supports :=
  Monotone e ∧ 0 ≤ δ ∧ ∀ j < L, ∃ (a b : Col) (h r : ℕ) (V : Map),
    a ≠ b ∧ r ≤ e j ∧ r ≤ h ∧ Cost k V (P.eval k) ∧
    allowance k a b (e j) h (e (j+1)) r V ≤ δ

def Holds (m : ℕ) (S : Pool) (G : Events) (U : Statements) :=
  ∀ f ∈ U, ∃ u, RowSize k S u 0 ∧ Matches k m G f u

theorem keep (ht : S ⊆ T) (hh : H ⊆ G) (hl : i ≤ j)
    (hu : Holds k i S G U) : Holds k j T H U := by
  intro f hf
  obtain ⟨u,hs,hg⟩ := hu f hf
  refine ⟨u,NandWires.mono k ht hs,?_⟩
  intro x hx
  exact Nat.le_trans (hg x (hh hx)) hl

theorem constant_holds (b : Bool) : Holds k i S G {fun _ ↦ b} := by
  rintro _ rfl
  refine ⟨fun _ ↦ (0,liftBit p b),⟨fun _ ↦ constant _,constant _⟩,?_⟩
  intro x _
  simp only [Good,Near,value,dotProduct_zero,sub_zero,sub_self]
  rw [← Nat.cast_zero]
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)

def Simulates (U U' : Statements) (a l : ℕ) :=
  ∀ (j : ℕ), j + l ≤ L → ∀ (S : Pool) (G : Events), W ⊆ S → Holds k (e j) S G U →
    ∃ (T : Pool) (H : Events), S ⊆ T ∧ H ⊆ G ∧
      Builds S T (a * (gateCost P).eval k) ∧
      loss k H ≤ loss k G + (a:ℝ)*δ ∧ Holds k (e (j+l)) T H U'

theorem series (h₁ : Simulates k P e L δ U U₁ a i)
    (h₂ : Simulates k P e L δ U₁ U₂ b j) :
    Simulates k P e L δ U U₂ (a+b) (i+j) := by
  intro o ho S G hs hu
  obtain ⟨M,F,hM,hF,hm,hf,hx⟩ := h₁ o (by omega) S G hs hu
  obtain ⟨Y,H,hY,hH,hy,he,hz⟩ := h₂ (o+i) (by omega) M F (hs.trans hM) hx
  rw [add_mul,Nat.cast_add,add_mul,← add_assoc,← Nat.add_assoc]
  exact ⟨Y,H,hM.trans hY,hH.trans hF,hm.series hy,he.trans (add_le_add hf le_rfl),hz⟩

theorem parallel (h₁ : Simulates k P e L δ U U₁ a i)
    (h₂ : Simulates k P e L δ U U₂ b i) :
    Simulates k P e L δ U (U₁ ∪ U₂) (a+b) i := by
  intro o ho S G hs hu
  obtain ⟨M,F,hM,hF,hm,hf,hx⟩ := h₁ o ho S G hs hu
  obtain ⟨Y,H,hY,hH,hy,he,hz⟩ := h₂ o ho M F (hs.trans hM) (keep k hM hF le_rfl hu)
  rw [add_mul,Nat.cast_add,add_mul,← add_assoc]
  refine ⟨Y,H,hM.trans hY,hH.trans hF,hm.series hy,he.trans (add_le_add hf le_rfl),?_⟩
  rintro f (h|h)
  · exact keep k hY hH le_rfl hx f h
  exact hz f h

theorem budget (hc : Supports k P e L δ) (h₁ : Simulates k P e L δ U U' a i)
    (ha : a ≤ b) (hi : i ≤ j) : Simulates k P e L δ U U' b j := by
  intro o ho S G hs hu
  obtain ⟨M,F,hM,hF,hm,hf,hx⟩ := h₁ o (by omega) S G hs hu
  exact ⟨M,F,hM,hF,hm.budget (Nat.mul_le_mul_right _ ha),
    hf.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hc.2.1)),
    keep k Set.Subset.rfl Set.Subset.rfl (hc.1 (Nat.add_le_add_left hi _)) hx⟩

end

/-! ## Compiling shared Boolean programs with level-sensitive noise -/

section

variable (k : ℕ)

variable {S T : Signals (IntervalTriangle.Table k)}

variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
    {U U' U₁ U₂ : Signals (Bits (aux k) × IntervalTriangle.Table k)}
variable {i j l m h a b : ℕ}

variable (P : Polynomial ℕ) (e : ℕ → ℕ) (L : ℕ) (δ : ℝ)

theorem nands (hc : Supports k P e L δ) (hr : 3 ≤ rounds k)
    (p₀ : Nands U U' a) : Simulates k P e L δ U U' a a := by
  induction p₀ with
  | wires h =>
    intro o _ S G _ hu
    rw [zero_mul]
    exact ⟨S,G,Set.Subset.rfl,Set.Subset.rfl,.wires Set.Subset.rfl,by simp,
      fun f hf ↦ hu f (h hf)⟩
  | constant _ y =>
    intro o _ S G _ _
    rw [zero_mul]
    exact ⟨S,G,Set.Subset.rfl,Set.Subset.rfl,.wires Set.Subset.rfl,by simp,constant_holds k y⟩
  | @gate _ f g hf hg =>
    intro o ho S G hs hu
    obtain ⟨a,b,h,r,V,hab,hm,hh,hv,hδ⟩ := hc.2.2 o ho
    obtain ⟨u,hsu,h₁⟩ := hu f hf
    obtain ⟨v,hsv,h₂⟩ := hu g hg
    obtain ⟨t₁,H,hH,he,hn⟩ :=
      GateResample.fixedGate k a b (e o) h (e (o+1)) r hab hm hh hr V h₁ h₂
    obtain ⟨T,hT,hb,ht⟩ := NandWires.gate k hs a b P hv hsu hsv t₁
    rw [one_mul,Nat.cast_one,one_mul]
    refine ⟨T,H,hT,hH,hb,he.trans (add_le_add le_rfl hδ),?_⟩
    rintro _ rfl
    exact ⟨_,ht,hn⟩
  | parallel _ _ ih ij =>
    exact parallel k P e L δ
      (budget k P e L δ hc ih le_rfl (Nat.le_add_right _ _))
      (budget k P e L δ hc ij le_rfl (Nat.le_add_left _ _))
  | series _ _ ih ij => exact series k P e L δ ih ij
  | budget _ hl ih => exact budget k P e L δ hc ih hl hl

theorem transfer (hc : Supports k P e L δ) (hr : 3 ≤ rounds k)
    (p₀ : Program U U' a l) : Simulates k P e L δ U U' (12*a) (12*l) := by
  induction p₀ with
  | base h => exact nands k P e L δ hc hr (NandWires.compile h)
  | parallel _ _ ih ij =>
    rw [mul_add]
    exact parallel k P e L δ ih ij
  | series _ _ ih ij =>
    rw [mul_add,mul_add]
    exact series k P e L δ ih ij
  | budget _ ha hl ih =>
    exact budget k P e L δ hc ih (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hl)

end

/-! ## Starting every decision with exact representations of its input bits -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)
local notation "Pool" => Signals (IntervalTriangle.Table k)

variable {S T : Signals (IntervalTriangle.Table k)}
local notation "h₀" => (2^(width (FreeSet.index k)-3) : ℕ)

variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
    {U U' U₁ U₂ : Signals (Bits (aux k) × IntervalTriangle.Table k)}
variable {i j l m h a b : ℕ}

variable (P : Polynomial ℕ) (e : ℕ → ℕ) (L : ℕ) (δ : ℝ)
theorem inputs : Holds k i S G (available k S) := by
  rintro _ (⟨b,hb,rfl⟩|⟨i,rfl⟩)
  · refine ⟨fun X ↦ (0,liftBit p (b X)),⟨fun _ ↦ constant _,NandDecrypt.lifted k hb⟩,?_⟩
    intro x _
    simp only [Good,Near,value,dotProduct_zero,sub_zero,sub_self]
    rw [← Nat.cast_zero]
    exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)
  refine ⟨fun _ ↦ NandDecrypt.own k i,⟨fun _ ↦ constant _,constant _⟩,?_⟩
  intro x _
  simp only [Good,Near,NandDecrypt.own_value,sub_self]
  rw [← Nat.cast_zero]
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)

def levels := 12 * ShallowPhase.depth k

def calls := 12 * ShallowPhase.gates k

noncomputable def work := ShallowPhase.publicGates k + calls k * (gateCost P).eval k

theorem evaluate (hr : SmudgedRow.Ready k) (hr' : 3 ≤ rounds k)
    (hc : Supports k P e (levels k) δ) (he : e (levels k) ≤ E)
    (hs : W ⊆ S) (c : Col) {u : Map} (hu : RowSize k S u 0) (G : Events) :
    ∃ (T : Pool) (H : Events) (v : Map), S ⊆ T ∧ H ⊆ G ∧
      Builds S T (work k P) ∧
      loss k H ≤ loss k G + (calls k:ℝ)*δ ∧ RowSize k T v 0 ∧
      ∀ x ∈ H, ∀ y : Bool, Near x.1 (u x.2) (liftBit p y) (h₀+4*E) →
        FreshNand.Good k x.1 y (v x.2) := by
  have hw : w ≤ d := Nat.le_mul_of_pos_left _ (by omega : 0 < 2*rounds k)
  obtain ⟨M,hs',hp,hp'⟩ := ShallowPhase.prepare k hr hw hs c hu
  obtain ⟨T,H,hT,hH,hb,hd,ht⟩ :=
    transfer k P e (levels k) δ hc hr' hp' 0 (by rw [zero_add]; exact le_rfl)
      M G (hs.trans hs') (inputs k)
  rw [zero_add] at ht
  obtain ⟨v,hv,hm⟩ := ht _ rfl
  refine ⟨T,H,v,hs'.trans hT,hH,hp.series hb,hd,hv,?_⟩
  intro x hx y hy
  rw [← NandDecrypt.decode k hr hy]
  exact Nat.le_trans (hm x hx) he

end

end FormalProof4FHE.LWE.GSWOneCircular.LayerNand
