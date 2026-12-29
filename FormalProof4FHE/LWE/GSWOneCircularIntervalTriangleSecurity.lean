import FormalProof4FHE.LWE.GSWOneCircularIntervalTriangleComparison

/-! # Polynomial circuits on a polylogarithmic triangular table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalTriangle
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size_eq)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)
open FreeSet (aux rounds)
open PrecisionBudget (span)
open NativeTriangle (gates per)

/-! ## Reconstructing the exterior of every stored column -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "q" => modulus k
local notation "d" => aux k
local notation "T" => Nat.choose (aux k) 2
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "r" => width (FreeSet.index k) / 3
variable (e : Fin (aux k) ⊕ Fin (dimension k - aux k) ≃ Fin (dimension k))
local notation "E" => e

open Restriction (extend masks Masks shift known)
local notation "big" => HelperEntropy.signals k
local notation "mid" => batch (modulus k) (aux k) (count k) (width k)
local notation "ext" => Masks (modulus k) (dimension k - aux k) (count k)
local notation "outer" => Bits (dimension k - aux k)

theorem extend_size (c : outer) (A : ext) :
    BatchSize mid W (extend E g pub c A) (adder W) := by
  have hq : q = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    change Has mid W (fun X ↦ Sum.elim X.1 A (e.symm i) j - shift E g pub c i j) _
    simp only [sub_eq_add_neg]
    cases e.symm i with
    | inl x => exact (plus hq (input.mask x j) (constant (-shift E g pub c i j))).budget (by omega)
    | inr x => exact (constant (A x j + -shift E g pub c i j)).budget (Nat.zero_le _)
  intro j
  simp only [extend,Pi.sub_apply,Pi.add_apply,add_sub_assoc]
  exact (plus hq (input.body j) (constant ((binaryEmbed c ᵥ* A) j -
    Layout.cross g N pub (known E c) j))).budget (by omega)

theorem exterior (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k)) :
    Mixture mid (Restriction.reduce E g pub D) ((queryPoly (queryPoly P)).eval k) := by
  let tape : ProbComp (outer × ext) := do
    let c ← $ᵗ outer
    let A ← $ᵗ ext
    return (c,A)
  let extendWith := fun x : outer × ext ↦ extend E g pub x.1 x.2
  have hx : Mixture big (liftObserver g N pub D) ((queryPoly P).eval k) := by
    rw [show liftObserver g N pub D = NativeResize.query k D 0 by
      funext X
      simp only [NativeResize.query,add_zero,liftObserver]]
    exact NativeResize.query_gate k D P hd 0
  obtain ⟨I,hI,z,f,hz,ht,hf,he⟩ := IntervalCover.Circuit.randomized tape extendWith
    (liftObserver g N pub D) (fun x ↦ bundle (extend_size k e x.1 x.2)) hx
  have heq : Restriction.reduce E g pub D = fun X ↦ tape >>= fun x ↦ liftObserver g N pub D
      (extendWith x X) := by
    funext X
    simp only [Restriction.reduce,tape,extendWith,bind_assoc,LawfulMonad.pure_bind]
  rw [heq]
  exact ⟨I,hI,z,f,hz,ht,fun i ↦ (hf i).budget (by
    rw [query_eval (queryPoly P)]
    exact Nat.le_succ _),he⟩

theorem gate_bound (P : Polynomial ℕ) :
    gates d M T r W + (queryPoly (queryPoly P)).eval k ≤ (NativeTriangle.budget P).eval k := by
  have he : (NativeTriangle.budget P).eval k =
      gates N M (N^2) W W + (queryPoly (queryPoly P)).eval k := by
    simp only [NativeTriangle.budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
    rfl
  rw [he]
  have hd : d ≤ N := room k
  have ht : T ≤ N^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  obtain ⟨hr,hs,hw⟩ := widths k
  have hh := hr.trans (hs.trans hw)
  unfold gates per adder
  gcongr

end

/-! ## A polylogarithmic input for all polynomial stored observers -/

section
variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k
local notation "T" => Nat.choose (aux k) 2
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "L" => span k
local notation "p" => modulus (FreeSet.index k)
local notation "r" => width (FreeSet.index k) / 3
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "E" => split k
local notation "small" => batch (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
  (width (FreeSet.index k))

theorem efficient (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k)) :
    Mixture small (observer k D) ((NativeTriangle.budget P).eval k) := by
  obtain ⟨hr,hs,hw⟩ := widths k
  obtain ⟨I,hI,z,f,hz,ht,hf,he⟩ := NativeTriangle.randomized E g pub a
    (show q = 2^W by unfold modulus; rfl) (show p = 2^w by unfold modulus; rfl)
    (show v = 2^r from rfl) rfl rfl (lift k) (large_split k)
    (hr.trans hs) hw µ (exterior k E P D hd)
  exact ⟨I,hI,z,f,hz,ht,fun i ↦ (hf i).budget (gate_bound k P),he⟩

def bitCount := (d+1)*T*w

theorem short (hr : 1 ≤ rounds k) :
    bitCount k ≤ 2304 * L^4 * (rounds k)^7 := by
  have hl : 1 ≤ L := hr.trans (Nat.log_le_self _ _)
  have hd : d ≤ 8*L*(rounds k)^2 := by
    unfold aux
    refine (Nat.mul_le_mul_left _ (FreeSet.above k hr)).trans_eq ?_
    ring
  have hx : d+1 ≤ 9*L*(rounds k)^2 := by
    have hp : 1 ≤ L * (rounds k)^2 := Nat.mul_pos hl (by positivity)
    nlinarith
  have ht : T ≤ (8*L*(rounds k)^2)^2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  exact (Nat.mul_le_mul (Nat.mul_le_mul hx ht) (FreeSet.above k hr)).trans_eq (by ring)

end

def Private := ∀ (P : Polynomial ℕ) (F : ∀ i, Table i → ProbComp Bool),
    (∀ i, Mixture (signals i) (F i) (P.eval i)) →
    negligible (fun i ↦ ENNReal.ofReal (difference i (F i)))

theorem sufficient (hl : OuterLWE.Secure FreeSet.index aux) (hs : Private) : Full := by
  refine (full_iff hl).mpr fun P F hf ↦ ?_
  exact hs (NativeTriangle.budget P) (fun i ↦ observer i (F i))
    (fun i ↦ efficient i P _ (hf i))

end FormalProof4FHE.LWE.GSWOneCircular.IntervalTriangle
