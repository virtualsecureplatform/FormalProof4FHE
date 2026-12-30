import FormalProof4FHE.LWE.GSWOneCircularNandWiresSimulation

/-! # Recovering the encrypted carry with a shared NAND circuit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NandDecrypt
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
open Finset
open NandWires (Holds RowSize)

/-! ## The decision bit for one encrypted carry -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "mag" => LatticeCrypto.centeredRepr

variable {S T : Signals (IntervalTriangle.Table k)}
local notation "h₀" => (2^(width (FreeSet.index k)-3) : ℕ)
local notation "top" => (width (FreeSet.index k)-1)
local notation "Wq" => (width (FreeSet.index k)-2)
local notation "F₀" => (2^(width (FreeSet.index k)-2) : ℕ)
local notation "Bit" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word

theorem lift_val (x : R) (r : ℕ) (e : ℤ) (h : x = (r:R) + (e:R))
    (hl : 0 ≤ (r:ℤ) + e) (hh : (r:ℤ) + e < p) :
    (x.val:ℤ) = (r:ℤ) + e := by
  let n₀ := ((r:ℤ) + e).toNat
  have he : (n₀:ℤ) = (r:ℤ)+e := Int.toNat_of_nonneg hl
  have hx : x = (n₀:R) := by
    rw [h,← Int.cast_natCast n₀,he,Int.cast_add,Int.cast_natCast]
  rw [hx,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : n₀ < p)]
  exact he

theorem sizes (hr : SmudgedRow.Ready k) :
    p = 4 * F₀ ∧ (2:ℕ)^top = 2 * F₀ ∧ h₀ + 4*E < F₀ := by
  have hw := hr.large
  have hp : p = 4 * F₀ := by
    rw [show p = 2^w by unfold modulus; rfl]
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,show 2+Wq=w by omega]
  obtain ⟨ha,hb⟩ := SmudgedRow.allowance k hr
  have hh : h₀ + 4*E ≤ SmudgedRow.tolerance k :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ha)
  exact ⟨hp,by rw [← pow_succ',show Wq+1=top by omega],by omega⟩

def digit (s : Ks) (u : Row) : Bool := (Bit w (value s u + (↑F₀:R))).getLsbD top

theorem decode (hr : SmudgedRow.Ready k) {s : Ks} {u : Row} {b : Bool}
    (hu : Near s u (liftBit p b) (h₀ + 4*E)) : digit k s u = b := by
  obtain ⟨hp,h₂,ha⟩ := sizes k hr
  have hw := hr.large
  let x₀ := if b then p/2 else 0
  let e := mag (value s u - liftBit p b)
  have he : e.natAbs < F₀ := lt_of_le_of_lt hu ha
  have h₀' : (x₀:R) = liftBit p b := by cases b <;> simp [x₀,liftBit]
  have hv : value s u + (↑F₀:R) = (↑(x₀+F₀:ℕ):R) + (e:R) := by
    rw [Nat.cast_add,h₀',show (e:R) = value s u - liftBit p b from
      (LatticeCrypto.centeredRepr_intCast _).symm]
    abel
  have hx : x₀ ≤ p/2 := by unfold x₀; split <;> omega
  have hval := lift_val k _ _ _ hv (by omega) (by omega)
  have ht : top < w := by omega
  rw [digit,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word,
    BitVec.getLsbD_ofNat,decide_eq_true ht,Bool.true_and,Nat.testBit_eq_decide_div_mod_eq,h₂]
  cases b <;> simp only [x₀,↓reduceIte,Bool.false_eq_true] at hval
  · rw [Nat.div_eq_of_lt (by omega)]
    decide
  rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
  decide

end

/-! ## Representing public bits and secret coordinates as ciphertext rows -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "spec" => Bits (aux k) × IntervalTriangle.Table k
local notation "Pool" => Signals (IntervalTriangle.Table k)
local notation "Statements" => Signals (Bits (aux k) × IntervalTriangle.Table k)

variable {S T : Signals (IntervalTriangle.Table k)}
local notation "Stamp" => IntervalTriangle.Table k → ZMod (modulus (FreeSet.index k))
local notation "Bit" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word

variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}

def available (S : Pool) : Statements :=
  {f | ∃ b : Tr → Bool, Builds S {b} 0 ∧ f = fun x ↦ b x.2} ∪
    Set.range (fun i : I ↦ fun x : spec ↦ x.1 i)

theorem lifted {b : Tr → Bool} (h : Builds S {b} 0) :
    Has S w (fun X ↦ liftBit p (b X)) 0 := by
  have ht (i : Fin w) :
      Builds S {fun X ↦ (Bit w (liftBit p (b X))).getLsbD i.val} 0 := by
    let r := (Bit w (liftBit p true)).getLsbD i.val
    have he (v : Bool) : (Bit w (liftBit p v)).getLsbD i.val = if r then v else false := by
      cases v
      · simp [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word,liftBit]
      simp [r]
    simp only [he]
    cases r
    · exact Builds.constant S false
    exact h
  simpa only [Fintype.card_fin,mul_zero] using! bank _ ht

def own (i : I) : Row := (Pi.single i (-(↑(p/2:ℕ):R)),0)

theorem own_value (i : I) (s : Ks) : value s (own k i) = liftBit p (s i) := by
  cases hs : s i <;> simp [value,own,dotProduct_single,binaryEmbed,hs,liftBit]

theorem inputs : Holds k S G (available k S) := by
  rintro _ (⟨b,hb,rfl⟩|⟨i,rfl⟩)
  · refine ⟨fun X ↦ (0,liftBit p (b X)),⟨fun _ ↦ constant _,lifted k hb⟩,?_⟩
    intro x _
    simp only [Good,Near,value,dotProduct_zero,sub_zero,sub_self]
    rw [← Nat.cast_zero]
    exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)
  refine ⟨fun _ ↦ own k i,⟨fun _ ↦ constant _,constant _⟩,?_⟩
  intro x _
  simp only [Good,Near,own_value,sub_self]
  rw [← Nat.cast_zero]
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)

theorem each_bit {X : Type} {A : Signals X} {f : X → R} (h : Has A w f 0) (j : Fin w) :
    Builds A {fun x ↦ (Bit w (f x)).getLsbD j.val} 0 :=
  h.series (.wires (Set.singleton_subset_iff.mpr ⟨j,rfl⟩))

theorem public_word {f : Stamp} (h : Has S w f 0) :
    Has (available k S) w (fun x ↦ f x.2) 0 := by
  apply Builds.wires
  rintro _ ⟨i,rfl⟩
  exact Or.inl ⟨_,each_bit k h i,rfl⟩

theorem select {f : Stamp} (h : Has S w f 0) (i : I) :
    Has (available k S) w (fun x ↦ binaryEmbed x.1 i * f x.2) w := by
  have hs : Builds (available k S) {fun x ↦ x.1 i} 0 := single (Or.inr ⟨i,rfl⟩)
  have ht (j : Fin w) : Builds (available k S)
      {fun x ↦ (Bit w (binaryEmbed x.1 i * f x.2)).getLsbD j.val} 1 := by
    have he (x : spec) : (Bit w (binaryEmbed x.1 i * f x.2)).getLsbD j.val =
        (x.1 i && (Bit w (f x.2)).getLsbD j.val) := by
      cases hh : x.1 i <;>
        simp [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word,binaryEmbed,hh]
    simp only [he]
    exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine
      hs (each_bit k (public_word k h) j) (· && ·)
  simpa only [Fintype.card_fin,mul_one] using! bank _ ht

end

/-! ## Counting the encrypted evaluation of the top bit -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "spec" => Bits (aux k) × IntervalTriangle.Table k
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)
local notation "Pool" => Signals (IntervalTriangle.Table k)

variable {S T : Signals (IntervalTriangle.Table k)}
local notation "h₀" => (2^(width (FreeSet.index k)-3) : ℕ)
local notation "top" => (width (FreeSet.index k)-1)
local notation "F₀" => (2^(width (FreeSet.index k)-2) : ℕ)

variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
local notation "U" => available k S

def countGates :=
  d * (w + adder w) + scaleCost w + adder w + adder w

theorem length (hr : 1 ≤ rounds k) : countGates k ≤ 32*d^3 := by
  have hw : w ≤ d := Nat.le_mul_of_pos_left _ (by omega : 0 < 2*rounds k)
  have h₀' : 1 ≤ w := by
    change 1 ≤ (FreeSet.index k + 1)^2
    exact Nat.one_le_pow _ _ (by omega)
  have hd := h₀'.trans hw
  have ha : adder w ≤ 6*d^2 := by
    rw [adder]
    refine (Nat.mul_le_mul hw (show 4*w+2 ≤ 6*d by omega)).trans ?_
    exact le_of_eq (by ring)
  have hb : scaleCost w ≤ d*(2*(6*d^2)) := Nat.mul_le_mul hw (Nat.mul_le_mul_left _ ha)
  rw [countGates]
  refine (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hw ha)) hb) ha) ha).trans ?_
  nlinarith only [Nat.le_self_pow (show 2 ≠ 0 by decide) d,
    Nat.pow_le_pow_right hd (show 2 ≤ 3 by decide)]

theorem dot {u : Map} (hu : RowSize k S u 0) :
    Has U w (fun x ↦ binaryEmbed x.1 ⬝ᵥ (u x.2).1) (d * (w+adder w)) := by
  have hp : p = 2^w := by unfold modulus; rfl
  simpa only [dotProduct,card_univ,Fintype.card_fin] using!
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hp
      (fun (i : I) (x : spec) ↦ binaryEmbed x.1 i * (u x.2).1 i)
      (fun i ↦ select k (hu.1 i) i) univ

theorem phase_word {u : Map} (hu : RowSize k S u 0) :
    Has U w (fun x ↦ value x.1 (u x.2) + (↑F₀:R)) (countGates k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have hd := negate hp (dot k hu)
  have hv := plus hp (public_word k hu.2) hd
  simpa only [countGates,value,sub_eq_add_neg,zero_add,add_zero] using!
    plus hp hv (constant (↑F₀:R))

theorem circuit (hr : SmudgedRow.Ready k) {u : Map} (hu : RowSize k S u 0) :
    Builds U {fun x ↦ digit k x.1 (u x.2)} (countGates k) := by
  have hw := hr.large
  rw [← Nat.add_zero (countGates k)]
  exact (phase_word k hu).series (.wires (Set.singleton_subset_iff.mpr ⟨⟨top,by omega⟩,rfl⟩))

theorem evaluate (hr : SmudgedRow.Ready k) (hs : W ⊆ S)
    (a b : Col) (hab : a ≠ b) (hr' : 3 ≤ rounds k) (P : Polynomial ℕ)
    {V : Map} (hc : Cost k V (P.eval k)) {u : Map} (hu : RowSize k S u 0) (G : Events) :
    ∃ (T : Pool) (H : Events) (v : Map), S ⊆ T ∧ H ⊆ G ∧
      Builds S T (12*countGates k * (NandWires.gateCost P).eval k) ∧
      loss k H ≤ loss k G + ((12*countGates k:ℕ):ℝ)*allowance k a b V ∧ RowSize k T v 0 ∧
      ∀ x ∈ H, ∀ y : Bool, Near x.1 (u x.2) (liftBit p y) (h₀+4*E) → Good k x.1 y (v x.2) := by
  obtain ⟨T,H,hT,hH,hb,he,ht⟩ :=
    NandWires.transfer k (G := G) a b P hab hr' hc (circuit k hr hu) hs (inputs k)
  obtain ⟨v,hv,hm⟩ := ht _ rfl
  refine ⟨T,H,v,hT,hH,hb,he,hv,?_⟩
  intro x hx y hy
  rw [← decode k hr hy]
  exact hm x hx

end

end FormalProof4FHE.LWE.GSWOneCircular.NandDecrypt
