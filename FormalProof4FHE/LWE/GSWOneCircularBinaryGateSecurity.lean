import FormalProof4FHE.LWE.GSWOneCircularBinaryGateDistribution

/-! # A sufficient gate correctness condition on ordinary LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BinaryGate
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux rounds)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)

open OnePairPhase (Cost)
open ExactFamily (limit)

open IntervalCover.Circuit.Gates.Decode (queryCost)

/-! ## The cost of the input shift and signed output correction -/

section
variable {q d n w u : ℕ}
local notation "Raw" => BatchTranscript (ZMod q) d n
local notation "S" => batch q d n w

theorem into (hq : q = 2^w) (Y : Raw) :
    Builds S (pull (fun X ↦ X + Y) S) ((d+1)*n*w*adder w) := by
  refine bundle ⟨fun i j ↦ ?_,fun j ↦ ?_⟩
  · simpa only [zero_add] using! plus hq (input.mask i j) (constant (Y.1 i j))
  simpa only [zero_add] using! plus hq (input.body j) (constant (Y.2 j))

theorem translated (hq : q = 2^w) (Y : Raw) {f : Raw → ZMod q} (hf : Has S w f u) :
    Has S w (fun X ↦ f (X + Y)) ((d+1)*n*w*adder w + u) := by
  have ht := (into hq Y).series (hf.subst (fun X ↦ X + Y))
  simpa only [Has,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def] using! ht

theorem word [NeZero q] (hq : q = 2^w) (Y : Raw) {f : Raw → ZMod q} (hf : Has S w f u)
    (r : Bool × Bool) (c : ZMod q) :
    Has S w (fun X ↦ orient r (f (X+Y) - c))
      ((d+1)*n*w*adder w + u + adder w + scaleCost w) := by
  have ht : Has S w (fun X ↦ f (X+Y) - c) ((d+1)*n*w*adder w + u + adder w) := by
    simp only [sub_eq_add_neg]
    simpa only [add_zero] using plus hq (translated hq Y hf) (constant (-c))
  unfold orient
  by_cases hr : (r.1 ^^ r.2) = true
  · simp only [hr,↓reduceIte]
    exact negate hq ht
  simp only [hr]
  exact ht.budget (Nat.le_add_right _ _)

end

/-! ## Polynomial simulation of the corrected row -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Gate" => (Bool × Bool) → ZMod (modulus (FreeSet.index k))
local notation "Plain" => Bool × Bool
local notation "Encode" => (Bool × Bool) → Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))

noncomputable def work (P : Polynomial ℕ) :=
  let h := (Polynomial.X+1)^2
  let u := h*(4*h+2)
  queryPoly P + u + h*(2*u)

theorem budget (P : Polynomial ℕ) :
    (d+1)*n*w*adder w + P.eval k + adder w + scaleCost w ≤ (work P).eval k := by
  have hd := IntervalTriangle.room k
  have hn := IntervalOrdinary.length k
  have hw := (IntervalTriangle.widths k).2.2
  have he : (work P).eval k = (queryPoly P).eval k + adder (width k) + scaleCost (width k) := by
    simp only [work,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
    rfl
  have ht : (d+1)*n*w*adder w + P.eval k ≤ (queryPoly P).eval k := by
    rw [query_eval,queryCost]
    refine le_trans ?_ (Nat.le_succ _)
    unfold adder
    gcongr
  rw [he]
  refine Nat.add_le_add (Nat.add_le_add ht ?_) ?_
  · unfold adder
    gcongr
  unfold scaleCost adder
  gcongr

theorem gates (i j : I) (L : Encode) (G : Gate) (r : Plain)
    {U : Map} (P : Polynomial ℕ) (hu : Cost k U (P.eval k)) :
    Cost k (compile k i j L G r U) ((work P).eval k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  let V := affine k i j (G ∘ flip r)
  let Y := shift k i j L r
  constructor
  · intro u
    have he : (fun X ↦ (compile k i j L G r U X).1 u) =
        fun X ↦ orient r ((U (X + Y)).1 u - V.1 u) := by
      funext X
      unfold compile post orient
      split <;> rfl
    rw [he]
    exact (word hp Y (hu.1 u) r (V.1 u)).budget (budget k P)
  have he : (fun X ↦ (compile k i j L G r U X).2) =
      fun X ↦ orient r ((U (X + Y)).2 - V.2) := by
    funext X
    unfold compile post orient
    split <;> rfl
  rw [he]
  exact (word hp Y hu.2 r V.2).budget (budget k P)

end

/-! ## A sufficient two-input correctness condition -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "R₀" => rounds k
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Gate" => (Bool × Bool) → ZMod (modulus (FreeSet.index k))
local notation "Plain" => Bool × Bool
local notation "Encode" => (Bool × Bool) → Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))

def Accurate (z : ℕ) (L : Encode) (G : Gate) (U : Map) :=
  2 * ((n:ℝ) * failure k L G U) ≤ (limit z k : ℝ)+1

def ExistsGate (z u : ℕ) :=
  ∃ (L : Encode) (G : Gate) (U : Map), Linear k L ∧ Target k G ∧ Cost k U u ∧ Accurate k z L G U

theorem many (hr : 1 ≤ R₀) : 2 ≤ d := by
  have hw : 1 ≤ w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  exact (Nat.le_mul_of_pos_right 2 hr).trans (Nat.le_mul_of_pos_right _ hw)

theorem sufficient (hr : 1 ≤ R₀) (P : Polynomial ℕ) {z : ℕ} (h : ExistsGate k z (P.eval k)) :
    SparsePhase.Enough k z ((work P).eval k) := by
  obtain ⟨L,G,U,hl,hg,hu,he⟩ := h
  let i : I := ⟨0,(by have := many k hr; omega)⟩
  let j : I := ⟨1,many k hr⟩
  obtain ⟨r,hf⟩ := fixed k i j hl hg U
  refine ⟨i,j,compile k i j L G r U,show 0 < (1:ℕ) by decide,gates k i j L G r P hu,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)) (by norm_num)) he

def conjunction (x : Plain) : R := if x.1 && x.2 then -(2^b) else 0

def inputs (A C : Ys) (x : Plain) : Ys :=
  (if x.1 then A else 0) + (if x.2 then C else 0)

theorem and_target : Target k (conjunction k) := by
  simp [Target,cross,conjunction]

theorem separated (A C : Ys) : Linear k (inputs k A C) := by
  intro c
  simp [cross,inputs]

def HasAnd (z u : ℕ) :=
  ∃ (A C : Ys) (U : Map), Cost k U u ∧ Accurate k z (inputs k A C) (conjunction k) U

theorem from_and {z u : ℕ} (h : HasAnd k z u) : ExistsGate k z u := by
  obtain ⟨A,C,U,hu,he⟩ := h
  exact ⟨_,_,U,separated k A C,and_target k,hu,he⟩

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem family (hl : regular) (z : ℕ) (P : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, ExistsGate i z (P.eval i)) : Operational.Reusable noise ∧ Full := by
  apply SparsePhase.family hl z (work P)
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 1),h] with i hr hi
  exact sufficient i hr P hi

theorem and_gate (hl : regular) (z : ℕ) (P : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, HasAnd i z (P.eval i)) : Operational.Reusable noise ∧ Full :=
  family hl z P (h.mono fun i hi ↦ from_and i hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.BinaryGate
