import FormalProof4FHE.LWE.GSWOneCircularAvoidFamily
import FormalProof4FHE.LWE.GSWOneCircularHalf

/-! # Separating the hidden quadratic directions without noise flooding -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Orbit
open GSWSampling GSWSelfKey GSWQuadraticPreimageGSW Restriction
open Sketch (Vec)

variable {q n d l : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ)

abbrev Pivots (q d : ℕ) := Triangle.Index d → ZMod q
local notation "M" => errorCount g n p

def scalar (z : Pivots q d) (x y : Fin n) : ZMod q :=
  match e.symm x, e.symm y with
  | .inl i, .inl j => if h : i ≠ j then z (Triangle.slot i j h) else 0
  | _, _ => 0

def spread (z : Pivots q d) : Vec q M :=
  Fin.addCases (fun _ ↦ 0) fun c ↦
    match (fullLayout g n).coordinate c with
    | none => 0
    | some j => (fullLayout g n).weight c * scalar e z (encryptedIndex g c) j

omit [NeZero q] in
theorem scalar_add (z w : Pivots q d) (x y : Fin n) :
    scalar e (z+w) x y = scalar e z x y + scalar e w x y := by
  unfold scalar
  cases e.symm x <;> cases e.symm y <;> simp
  split <;> simp

theorem spread_add (z w : Pivots q d) :
    spread e g p (z+w) = spread e g p z + spread e g p w := by
  funext j
  rw [Pi.add_apply]
  refine Fin.addCases (m := p) (n := columns g n) (fun _ ↦ ?_) (fun c ↦ ?_) j
  · simp [spread]
  cases hc : (fullLayout g n).coordinate c <;> simp [spread, hc, scalar_add, mul_add]

omit [NeZero q] in
theorem scalar_signal (s : Fin d → Bool) (x y : Fin n) :
    scalar e (Triangle.signal 0 s : Pivots q d) x y =
      if y = x then 0 else -(Restriction.hidden e s x * Restriction.hidden e s y) := by
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  cases a <;> cases b <;> simp [scalar, Restriction.hidden, join]
  rename_i i j
  by_cases h : i = j
  · subst j; simp
  simp [h, Ne.symm h, Triangle.signal_slot]

theorem phase (s : Fin d → Bool) :
    spread e g p (Triangle.signal 0 s) = internal e g p s := by
  funext j
  refine Fin.addCases (m := p) (n := columns g n) (fun _ ↦ ?_) (fun c ↦ ?_) j
  · simp [spread, internal, Layout.cross]
  cases hc : (fullLayout g n).coordinate c with
  | none => simp [spread, internal, Layout.cross, hc, quadratic_eq_zero_of_body g c hc]
  | some i =>
    by_cases hi : i = encryptedIndex g c
    · subst i
      simp [spread, internal, Layout.cross, hc, quadratic_eq_zero_of_diagonal g c hc, scalar_signal]
    simp [spread, internal, Layout.cross, hc, quadratic, hi, scalar_signal, dotProduct, mulVec, mul_ite]
    ring

variable (hg : 0 < g.levels)

def pivot (hg : 0 < g.levels) (u : Triangle.Index d) : Fin M :=
  let ij := Half.pair u
  Fin.natAdd p (selfKeyColumn (e (.inl ij.1)) (e (.inl ij.2)).succ ⟨0,hg⟩)

def extract (hg : 0 < g.levels) (b : Vec q M) : Pivots q d :=
  fun u ↦ b (pivot e g p hg u)

theorem section_eq (z : Pivots q d) : extract e g p hg (spread e g p z) = z := by
  funext u
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers u
  have hs : Triangle.slot i j h.ne = Triangle.rank i j h := by
    unfold Triangle.slot
    simp [min_eq_left h.le, max_eq_right h.le]
  simp [extract, pivot, Half.pair_rank, spread, fullLayout, selfKeyLayout, encryptedIndex,
    scalar, h.ne, hs, TFHE.Gadget.Base.gadget]

def erase (hg : 0 < g.levels) (b : Vec q M) :=
  b - spread e g p (extract e g p hg b)

theorem restore (b : Vec q M) :
    erase e g p hg b + spread e g p (extract e g p hg b) = b := sub_add_cancel _ _

theorem invariant (b : Vec q M) (z : Pivots q d) :
    erase e g p hg (b + spread e g p z) = erase e g p hg b := by
  have h : extract e g p hg (b + spread e g p z) =
      extract e g p hg b + z := by
    funext u
    exact congrArg (fun x ↦ b (pivot e g p hg u) + x) (congrFun (section_eq e g p hg z) u)
  rw [erase, h, spread_add, erase]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.Orbit
