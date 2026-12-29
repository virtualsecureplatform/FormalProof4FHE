import FormalProof4FHE.LWE.GSWOneCircularHintBatchesSecurity

/-! # Joint affine samples with all triangle parities and a logarithmic record -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintCycles
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalTriangle (observer)

open PairSyndrome (hint cut pad)
open HintBatches (SmallAt Covers gap)
open PrecisionBudget (span)

/-! ## Recovering the full hint from a star and the triangle parities -/

section
variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)

/-- The star at vertex a, filled by zero on the diagonal. -/
def star (a : I) (h : Rows) : Ks := fun i ↦
  if ha : a < i then h (Triangle.rank a i ha)
  else if hi : i < a then h (Triangle.rank i a hi) else false

/-- The triangle parity on the base edge c and the two spokes from a. -/
def triangles (a : I) (h : Rows) : Rows := hint k (star k a h) h

theorem recovers (a : I) (h : Rows) :
    hint k (star k a h) (triangles k a h) = h := by
  funext c
  simp [triangles, hint, pad]

theorem spoke (a : I) (s : Ks) (t : Rows) (i : I) :
    star k a (hint k s t) i = (star k a t i ^^ s a ^^ s i) := by
  rcases lt_trichotomy a i with hi|hi|hi
  · simp [star, hi, hint, pad, cut, Half.pair_rank]
  · subst i
    simp [star]
  simp [star, hi, hi.not_gt, hint, pad, cut, Half.pair_rank,
    Bool.xor_comm (s i) (s a)]

theorem cancellation (x y a i j t : Bool) :
    (t ^^ (i ^^ j) ^^ ((x ^^ a ^^ i) ^^ (y ^^ a ^^ j))) = (t ^^ (x ^^ y)) := by
  cases a <;> cases i <;> cases j <;> simp

theorem entry (s : Ks) (t : Rows) (c : Col) :
    hint k s t c = (t c ^^ (s (Half.pair c).1 ^^ s (Half.pair c).2)) := rfl

theorem invariant (a : I) (s : Ks) (t : Rows) :
    triangles k a (hint k s t) = triangles k a t := by
  funext c
  simp only [triangles,entry,spoke]
  exact cancellation _ _ _ _ _ _

theorem same (a : I) (h v : Rows) :
    triangles k a h = triangles k a v ↔ ∃ s, hint k s h = v := by
  constructor
  · intro he
    refine ⟨fun i ↦ star k a h i ^^ star k a v i, ?_⟩
    conv_rhs => rw [← recovers k a v]
    rw [← he]
    funext c
    simp only [triangles, entry, Bool.xor_assoc,
      Bool.xor_left_comm (star k a v (Half.pair c).1) (star k a h (Half.pair c).2)]
  rintro ⟨s,rfl⟩
  exact (invariant k a s h).symm

end

/-! ## Combining unrestricted triangle parities with a compressed record of the hint -/

section
variable (k : ℕ)
local notation "d" => aux k
local notation "I" => Fin (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "L" => PrecisionBudget.span k

def Reads (a : I) (D : Both) (r : ℕ) :=
  ∃ label : (Rows) → Bits r, ∀ h v,
    triangles k a h = triangles k a v → label h = label v → D h = D v

theorem all (a : I) (D : Both) : Reads k a D (d-1) := by
  have hn : Fintype.card {i : I // i ≠ a} = d-1 := by simp
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨fun h i ↦ star k a h (e.symm i).val, ?_⟩
  intro h v he ht
  have hh : star k a h = star k a v := by
    funext i
    by_cases hi : i = a
    · subst i; simp [star]
    simpa using congrFun ht (e ⟨i,hi⟩)
  apply congrArg D
  calc
    h = _ := (recovers k a h).symm
    _ = _ := by rw [he,hh]
    _ = v := recovers k a v

theorem covers {a : I} {D : Both} {r : ℕ} (hd : Reads k a D r) :
    Covers k D (2^r) := by
  obtain ⟨label,hlabel⟩ := hd
  intro t
  let g := fun s ↦ label (hint k s t)
  let pick := Function.invFun g
  refine ⟨Bits r, inferInstance, by simp [Bits],
    g, fun y ↦ hint k (pick y) t, fun s ↦ hlabel _ _ ?_ ?_⟩
  · rw [invariant,invariant]
  change g s = g (Function.invFun g (g s))
  exact (Function.invFun_eq (f := g) ⟨s,rfl⟩).symm

noncomputable def menu (c : ℕ) : Polynomial ℕ := (Polynomial.X+1)^c

theorem cover_le (a : I) (c : ℕ) (D : Both) {r : ℕ} (hr : r ≤ c * L)
    (hd : Reads k a D r) : Covers k D ((menu c).eval k) := by
  intro t
  obtain ⟨B,f,hb,h⟩ := covers k hd t
  refine ⟨B,f,hb.trans ?_,h⟩
  simp only [menu,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans ?_
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) _

end

/-! ## Both tables with all triangle parities and a logarithmic number of additional bits -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "Both" i:arg => Bits (Nat.choose (aux i) 2) → Table i → Table i → ProbComp Bool

theorem secure (hl : regular) (P : Polynomial ℕ) (c : ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ a : Fin (aux i), ∀ D : Both i, SmallAt i D (P.eval i) →
        ∀ r ≤ c * span i, Reads i a D r → gap i D ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := HintBatches.secure hl P (menu c)
  exact ⟨δ,hd,fun i a D hf _ hr hd' ↦ hp i D hf (cover_le i a c D hr hd')⟩

theorem stored (hl : regular) (P : Polynomial ℕ) (c : ℕ) (F : Observers) (hf : Small F P)
    (hh : ∀ᶠ i in atTop, ∃ a : Fin (aux i),
      Reads i a (PairSyndrome.read i (observer i (F i))) (c * span i)) :
    DigitSlice.Secure noise F := by
  apply HintBatches.compiled hl P (menu c) F hf
  filter_upwards [hh] with i hi
  obtain ⟨a,ha⟩ := hi
  exact cover_le i a c _ le_rfl ha

end

end FormalProof4FHE.LWE.GSWOneCircular.HintCycles
