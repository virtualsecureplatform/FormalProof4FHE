import FormalProof4FHE.LWE.GSWOneCircularCarrySaveReduction
import FormalProof4FHE.LWE.GSWOneCircularOrdinaryNandSecurity

/-! # A shallow Boolean circuit for the encrypted carry decision -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShallowPhase
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux)
open RefreshStep (value)
open Finset
open NandWires (RowSize)
open Shallow (Program Present)
open NandDecrypt (available digit each_bit public_word)

/-! ## Preparing a phase as the sum of one word per coordinate and an offset -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "spec" => Bits (aux k) × IntervalTriangle.Table k
local notation "Statements" => Signals (Bits (aux k) × IntervalTriangle.Table k)

variable {S T : Signals (IntervalTriangle.Table k)}
local notation "Stamp" => IntervalTriangle.Table k → ZMod (modulus (FreeSet.index k))
local notation "F₀" => (2^(width (FreeSet.index k)-2) : ℕ)
local notation "Bit" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word
local notation "U" => available k S
local notation "Vec" => Bits (aux k) × IntervalTriangle.Table k → BitVec (width (FreeSet.index k))

def publicRow (u : Map) : Map := fun X ↦ (-(u X).1,(u X).2 + ↑F₀)

theorem publicSize {u : Map} (hu : RowSize k S u 0) :
    RowSize k S (publicRow k u) (scaleCost w + adder w) := by
  have hp : p = 2^w := by unfold modulus; rfl
  constructor
  · intro i
    exact (negate hp (hu.1 i)).budget (by omega)
  exact (plus hp hu.2 (constant (↑F₀:R))).budget (by omega)

def term (v : Map) : Option I → Vec
  | none => fun x ↦ Bit w (v x.2).2
  | some i => fun x ↦ Bit w (binaryEmbed x.1 i * (v x.2).1 i)

theorem wordSum {ι : Type} (f : ι → R) (s : Finset ι) :
    ∑ i ∈ s, Bit w (f i) = Bit w (∑ i ∈ s, f i) := by
  have hp : p = 2^w := by unfold modulus; rfl
  induction s using Finset.induction_on with
  | empty =>
    simp [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,word_add hp]

theorem total (u : Map) (x : spec) :
    ∑ i, term k (publicRow k u) i x = Bit w (value x.1 (u x.2) + (↑F₀:R)) := by
  have hp : p = 2^w := by unfold modulus; rfl
  rw [Fintype.sum_option]
  simp only [term,publicRow,Pi.neg_apply,mul_neg]
  rw [wordSum k,← word_add hp,Finset.sum_neg_distrib,value,dotProduct]
  congr 1
  abel

theorem select {f : Stamp} (h : Has S w f 0) (i : I) :
    Program U (CarrySave.wires (fun x ↦ Bit w (binaryEmbed x.1 i * f x.2))) w 1 := by
  have hs : Builds U {fun x ↦ x.1 i} 0 := single (Or.inr ⟨i,rfl⟩)
  have ht (j : ℕ) (hj : j < w) :
      Program U {fun x ↦ (Bit w (binaryEmbed x.1 i * f x.2)).getLsbD j} 1 1 := by
    have he (x : spec) : (Bit w (binaryEmbed x.1 i * f x.2)).getLsbD j =
        (x.1 i && (Bit w (f x.2)).getLsbD j) := by
      cases hh : x.1 i <;>
        simp [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word,binaryEmbed,hh]
    simp only [he]
    exact .base (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine
      hs (each_bit k (public_word k h) ⟨j,hj⟩) (· && ·))
  simpa only [mul_one] using! CarrySave.allBits _ ht

theorem terms {v : Map} (h : RowSize k S v 0) :
    ∃ (A : Statements), Program U A ((d+1)*w) 1 ∧ ∀ i, Present A (term k v i) := by
  have hg (i : Option I) : Program U (CarrySave.wires (term k v i)) w 1 := by
    cases i
    · exact (Program.base (public_word k h.2)).budget (Nat.zero_le _) (by decide)
    exact select k (h.1 _) _
  have hh : ∀ s : Finset (Option I), ∃ A, Program U A (s.card*w) 1 ∧
      ∀ i ∈ s, Present A (term k v i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [card_empty,zero_mul]
      exact ⟨∅,Shallow.widen (.base (.wires (Set.empty_subset _))) (by decide),by simp⟩
    | insert i s hi ih =>
      obtain ⟨A,ha,hb⟩ := ih
      rw [card_insert_of_notMem hi,Nat.succ_mul]
      refine ⟨_,ha.parallel (hg i),?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact CarrySave.ready.mpr Set.subset_union_right
      exact fun l hl ↦ Or.inl (hb _ hj _ hl)
  simpa only [card_univ,Fintype.card_option,Fintype.card_fin,mem_univ,forall_true_left] using hh univ

end

/-! ## A circuit of logarithmic depth and quadratic size for one carry bit -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Q₀" => Polynomial.eval k (IntervalCover.Circuit.Gates.Decode.queryPoly 0)

variable {S T : Signals (IntervalTriangle.Table k)}
local notation "top" => (width (FreeSet.index k)-1)
local notation "U" => available k S

def height := Nat.log 2 d + 1

def depth := 9 * height k + 4

def gates := 40*d^2

theorem range (hd : 1 ≤ d) :
    d + 1 ≤ 2^height k ∧ 2^height k ≤ 2*d := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1 < 2) d,?_⟩
  rw [height,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

theorem size (hw : w ≤ d) (hd : 1 ≤ d) :
    (d+1)*w + (12*w*(2^height k-1)+(3*4^height k+2)) ≤ gates k := by
  have hb := (range k hd).2
  have hh : 4^height k ≤ (2*d)^2 := by
    rw [show 4=2^2 by decide,← pow_mul,mul_comm 2 (height k),pow_mul]
    exact Nat.pow_le_pow_left hb _
  refine (Nat.add_le_add (Nat.mul_le_mul (by omega : d+1 ≤ 2*d) hw)
    (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 12 hw)
      (by omega : 2^height k-1 ≤ 2*d))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hh) 2))).trans ?_
  unfold gates
  nlinarith

theorem decision (hr : SmudgedRow.Ready k) (hw : w ≤ d) {u : Map}
    (hv : RowSize k S (publicRow k u) 0) :
    Program U {fun x ↦ digit k x.1 (u x.2)} (gates k) (depth k) := by
  have hw' := hr.large
  have hd : 1 ≤ d := by omega
  have hh := (range k hd).1
  obtain ⟨A,ha,hf⟩ := terms k hv
  have ht := CarrySave.bit (term k (publicRow k u)) univ
    (fun i _ ↦ hf i) (h := height k) (by simpa using hh) (by omega) top (by omega)
  simp only [total] at ht
  exact (ha.series ht).budget (size k hw hd) (by unfold depth; omega)

noncomputable def publicGates := Q₀ * (scaleCost w + adder w)

theorem prepare (hr : SmudgedRow.Ready k) (hw : w ≤ d) (h : W ⊆ S) (c : Col)
    {u : Map} (hu : RowSize k S u 0) :
    ∃ T, S ⊆ T ∧ Builds S T (publicGates k) ∧
      Program (available k T) {fun x ↦ digit k x.1 (u x.2)} (gates k) (depth k) := by
  obtain ⟨T,hs,ht,hv⟩ := NandWires.store k h c (publicSize k hu)
  exact ⟨T,hs,ht,decision k hr hw hv⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ShallowPhase
