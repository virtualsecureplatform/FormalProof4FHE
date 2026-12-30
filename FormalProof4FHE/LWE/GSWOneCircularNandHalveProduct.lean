import FormalProof4FHE.LWE.GSWOneCircularNandDecryptEvaluation

/-! # A product of two chosen secret bits from repeated encrypted NAND -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NandHalve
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
open FreshNand (Good loss allowance)
open RefreshStep (Near liftBit value)
open PublicRefresh (row)
open Finset
open NandWires (RowSize)
open NandDecrypt (own)
open NandWires (gateCost)
open RefreshStep (rounded prepare)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open UniversalShuffle (integrate)

/-! ## One division using the encrypted decision circuit -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)
local notation "Pool" => Signals (IntervalTriangle.Table k)
local notation "Q₀" => Polynomial.eval k (IntervalCover.Circuit.Gates.Decode.queryPoly 0)

variable {S T : Signals (IntervalTriangle.Table k)}
variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
local notation "h₀" => (2^(width (FreeSet.index k)-3) : ℕ)
local notation "calls" => 12 * NandDecrypt.countGates k
local notation "S₀" => adder (width (FreeSet.index k))
local notation "S₁" => scaleCost (width (FreeSet.index k))

theorem even (hr : SmudgedRow.Ready k) : p = 2 * (p/2) :=
  (NativeHalf.even_of_width («w» := w) (by unfold modulus; rfl) (by have := hr.large; omega)).1

theorem correct (hr : SmudgedRow.Ready k) (s : Ks) (u v : Row)
    (hv : ∀ y : Bool, Near s (prepare h₀ u) (liftBit p y) (h₀+4*E) → Good k s y v)
    (x : ℕ) (hx : x ≤ 2*h₀) (hu : Near s u (2*(x:R)) (4*E)) :
    Near s (rounded u - v) (x:R) (4*E) := by
  have h := hr.inner
  obtain ⟨b,hb,he⟩ := RefreshStep.rounding (even k hr) s u hx (by omega) hu
  have h₁ := hv b hb
  unfold Good Near at h₁
  rw [Near,RefreshStep.sub,show value s (rounded u) - value s v - (x:R) =
    (value s (rounded u) - (x:R) - liftBit p b) - (value s v - liftBit p b) by abel]
  exact (centeredRepr_sub_natAbs_le _ _).trans (by omega)

theorem half_size {u : Map} (hu : RowSize k S u 0) :
    RowSize k S (fun X ↦ rounded (u X)) 0 := by
  have hp : p = 2^w := by unfold modulus; rfl
  exact ⟨fun i ↦ NativeHalf.half_has hp (hu.1 i),NativeHalf.half_has hp hu.2⟩

theorem feed {u : Map} (hu : RowSize k S u 0) :
    RowSize k S (fun X ↦ prepare h₀ (u X)) S₀ := by
  have hp : p = 2^w := by unfold modulus; rfl
  refine ⟨fun i ↦ ((half_size k hu).1 i).budget (Nat.zero_le _),?_⟩
  simpa only [RefreshStep.prepare,sub_eq_add_neg,zero_add] using!
    plus hp (half_size k hu).2 (constant (-(↑h₀:R)))

theorem finish {u v : Map} (hu : RowSize k S u 0) (hv : RowSize k S v 0) :
    RowSize k S (fun X ↦ rounded (u X) - v X) (S₁ + S₀) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have hh := half_size k hu
  constructor
  · intro i
    simpa only [Prod.fst_sub,Pi.sub_apply,sub_eq_add_neg,zero_add] using!
      plus hp (hh.1 i) (negate hp (hv.1 i))
  simpa only [Prod.snd_sub,sub_eq_add_neg,zero_add] using!
    plus hp hh.2 (negate hp hv.2)

noncomputable def stage (P : Polynomial ℕ) :=
  Q₀ * S₀ + calls * (gateCost P).eval k + Q₀ * (S₁ + S₀)

theorem single (hr : SmudgedRow.Ready k) (hs : W ⊆ S)
    (a b : Col) (hab : a ≠ b) (hr' : 3 ≤ rounds k) (P : Polynomial ℕ)
    {V : Map} (hc : Cost k V (P.eval k)) {u : Map} (hu : RowSize k S u 0) (G : Events) :
    ∃ (T : Pool) (H : Events) (v : Map), S ⊆ T ∧ H ⊆ G ∧ Builds S T (stage k P) ∧
      loss k H ≤ loss k G + (↑calls:ℝ)*allowance k a b V ∧ RowSize k T v 0 ∧
      ∀ z ∈ H, ∀ x : ℕ, x ≤ 2*h₀ → Near z.1 (u z.2) (2*(x:R)) (4*E) →
        Near z.1 (v z.2) (x:R) (4*E) := by
  obtain ⟨Y,hy,h₁,hp⟩ := NandWires.store k hs a (feed k hu)
  obtain ⟨M,F,v,hm,hf,h₂,he,hv,hd⟩ :=
    NandDecrypt.evaluate k hr (hs.trans hy) a b hab hr' P hc hp G
  have hw := hy.trans hm
  obtain ⟨T,ht,h₃,hu'⟩ := NandWires.store k (hs.trans hw) a
    (finish k (NandWires.mono k hw hu) hv)
  refine ⟨T,F,_,hw.trans ht,hf,(h₁.series h₂).series h₃,he,hu',?_⟩
  exact fun z hz ↦ correct k hr z.1 (u z.2) (v z.2) (hd z hz)

end

/-! ## Repeated division using the same ordinary input table -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)
local notation "Pool" => Signals (IntervalTriangle.Table k)

variable {S T : Signals (IntervalTriangle.Table k)}
variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
local notation "h₀" => (2^(width (FreeSet.index k)-3) : ℕ)
local notation "calls" => 12 * NandDecrypt.countGates k

theorem repeated (hr : SmudgedRow.Ready k) (hs : W ⊆ S)
    (a b : Col) (hab : a ≠ b) (hr' : 3 ≤ rounds k) (P : Polynomial ℕ)
    {V : Map} (hc : Cost k V (P.eval k)) {u : Map} (hu : RowSize k S u 0) (G : Events) (r : ℕ) :
    ∃ (T : Pool) (H : Events) (v : Map), S ⊆ T ∧ H ⊆ G ∧ Builds S T (r * stage k P) ∧
      loss k H ≤ loss k G + ((r*calls:ℕ):ℝ)*allowance k a b V ∧ RowSize k T v 0 ∧
      ∀ z ∈ H, ∀ x : ℕ, 2^r*x ≤ 4*h₀ → Near z.1 (u z.2) ↑(2^r*x:ℕ) (4*E) →
        Near z.1 (v z.2) (x:R) (4*E) := by
  induction r generalizing S G u with
  | zero =>
    rw [zero_mul]
    refine ⟨S,G,u,Set.Subset.rfl,Set.Subset.rfl,.wires Set.Subset.rfl,by simp,hu,?_⟩
    intro z _ x _ hx
    simpa using hx
  | succ r ih =>
    obtain ⟨Y,F,y,hY,hF,hy,he,ht,hp⟩ := single k hr hs a b hab hr' P hc hu G
    obtain ⟨T,H,v,hT,hH,hv,hl,hm,h₁⟩ := ih (hs.trans hY) ht F
    rw [Nat.succ_mul,add_comm (r * _),Nat.succ_mul,add_comm (r * _),Nat.cast_add,
      add_mul,← add_assoc]
    refine ⟨T,H,v,hY.trans hT,hH.trans hF,hy.series hv,hl.trans (add_le_add he le_rfl),hm,?_⟩
    intro z hz x hx hx'
    rw [pow_succ',mul_assoc] at hx hx'
    rw [Nat.cast_mul,Nat.cast_ofNat] at hx'
    exact h₁ z hz x (by omega) (hp z (hH hz) (2^r*x) (by omega) hx')

def start (i j : I) : Row := own k i + own k j

theorem start_phase (hr : SmudgedRow.Ready k) (i j : I) (s : Ks) :
    value s (start k i j) = liftBit p (s i ^^ s j) := by
  rw [start,SmudgedRow.add_value,NandDecrypt.own_value,NandDecrypt.own_value]
  cases s i <;> cases s j <;> simp [liftBit]
  exact (two_mul _).symm.trans (NativeHalf.top_zero (even k hr))

theorem launch (hr : SmudgedRow.Ready k) (i j : I) (s : Ks) :
    Near s (start k i j) ↑(2^t*RefreshStep.weight k (s i ^^ s j):ℕ) (4*E) := by
  rw [Near,start_phase k hr,(RefreshStep.scaled k hr.toReady _).2,sub_self,← Nat.cast_zero]
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)

noncomputable def callsTotal := t * calls

theorem parity (hr : SmudgedRow.Ready k) (i j : I)
    (a b : Col) (hab : a ≠ b) (hr' : 3 ≤ rounds k) (P : Polynomial ℕ)
    {V : Map} (hc : Cost k V (P.eval k)) :
    ∃ (v : Map) (H : Events), Cost k v (t * stage k P) ∧
      loss k H ≤ (callsTotal k:ℝ)*allowance k a b V ∧
      ∀ z ∈ H, Near z.1 (v z.2) (BitScale.result k (z.1 i ^^ z.1 j)) (4*E) := by
  have hu : RowSize k W (fun _ ↦ start k i j) 0 := ⟨fun _ ↦ constant _,constant _⟩
  obtain ⟨T,H,v,_,_,ht,he,hv,hp⟩ := repeated k hr (Set.Subset.refl W)
    a b hab hr' P hc hu Set.univ t
  have hc' := NandWires.chain k ht hv
  rw [add_zero] at hc'
  rw [FreshNand.loss_univ,zero_add] at he
  refine ⟨v,H,hc',he,?_⟩
  intro z hz
  have hx := hp z hz _ (RefreshStep.scaled k hr.toReady (z.1 i ^^ z.1 j)).1 (launch k hr i j z.1)
  rwa [RefreshStep.weight_cast] at hx

end

/-! ## The ordinary-table product row and its polynomial size -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "D" => WideCenter.room k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)

variable {S T : Signals (IntervalTriangle.Table k)}
variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
local notation "S₀" => adder (width (FreeSet.index k))
local notation "S₁" => scaleCost (width (FreeSet.index k))

noncomputable def price (P : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.X+1)^2 * (queryPoly 0 * LevelAverage.price +
    12 * (32 * Tangent.Clique.Direct.Flip.Original.size ^ 3) * gateCost P +
    queryPoly 0 * BinaryGate.work 0)

theorem budget (h : 1 ≤ rounds k) (P : Polynomial ℕ) : t * stage k P ≤ (price P).eval k := by
  have ht : t ≤ (k+1)^2 := (Nat.div_le_self _ _).trans (IntervalTriangle.widths k).2.2
  have hs : S₁ + S₀ ≤ (BinaryGate.work 0).eval k := by
    have he := BinaryGate.budget k 0
    omega
  have hn := (NandDecrypt.length k h).trans (Nat.mul_le_mul_left 32
    (Nat.pow_le_pow_left (IntervalTriangle.room k) 3))
  simp only [stage,price,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X,
    Tangent.Clique.Direct.Flip.Original.size_eq]
  have hu := LevelAverage.price_bound k
  gcongr

def pair (i j : I) (v : Map) : Map :=
  fun X ↦ BinaryGate.post k i j (BitScale.gate k) (false,false) (v X)

theorem size (i j : I) (P : Polynomial ℕ) {v : Map} (hv : Cost k v (P.eval k)) :
    Cost k (pair k i j v) ((BinaryGate.work P).eval k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  let u := BinaryGate.affine k i j (BitScale.gate k ∘ BinaryGate.flip (false,false))
  constructor
  · intro l
    have hh := (BinaryGate.word hp 0 (hv.1 l) (false,false) (u.1 l)).budget
      (BinaryGate.budget k P)
    simpa only [add_zero] using! hh
  have hh := (BinaryGate.word hp 0 hv.2 (false,false) u.2).budget (BinaryGate.budget k P)
  simpa only [add_zero] using! hh

theorem estimate (hr : SmudgedRow.Ready k) (i j : I) (v : Map) (H : Events)
    (hh : ∀ z ∈ H, Near z.1 (v z.2) (BitScale.result k (z.1 i ^^ z.1 j)) (4*E)) :
    OnePairPhase.error k i j (pair k i j v) ≤ loss k H := by
  rw [OnePairPhase.error,FreshNand.loss,LevelAverage.pair]
  refine expect_le_expect fun s _ ↦ integrate _ fun X ↦ ?_
  by_cases hx : (s,X) ∈ H
  · have h₁ := hh (s,X) hx
    have hg : OnePairPhase.Good k i j s (pair k i j v X) := by
      apply (BinaryGate.good k i j (BitScale.target k) (false,false) s (v X)).mpr
      change B + (mag (value s (v X) - BitScale.gate k
        (BinaryGate.flip (false,false) (BinaryGate.bits k i j s)))).natAbs ≤ D
      simp only [BinaryGate.flip,Equiv.coe_fn_mk,BinaryGate.bits,BitScale.gate,Bool.xor_false]
      exact (Nat.add_le_add_left h₁ _).trans hr.output
    simp [OnePairPhase.miss,FreshNand.bad,hx,hg]
  simp only [OnePairPhase.miss,FreshNand.bad,ite_eq_right hx]
  split <;> norm_num

theorem result (hr : SmudgedRow.Ready k) (i j : I)
    (a b : Col) (hab : a ≠ b) (hr' : 3 ≤ rounds k) (P : Polynomial ℕ)
    {V : Map} (hc : Cost k V (P.eval k)) :
    ∃ u, Cost k u ((BinaryGate.work (price P)).eval k) ∧
      OnePairPhase.error k i j u ≤ (callsTotal k:ℝ)*allowance k a b V := by
  obtain ⟨v,H,hv,he,hm⟩ := parity k hr i j a b hab hr' P hc
  have hl := budget k (by omega : 1 ≤ rounds k) P
  exact ⟨_,size k i j (price P) (v := v) ⟨fun l ↦ (hv.1 l).budget hl,hv.2.budget hl⟩,
    (estimate k hr i j v H hm).trans he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NandHalve
