import FormalProof4FHE.LWE.GSWOneCircularOrbitMaximal

/-! # Independent affine interpolation on the four corners of each pair -/

open Matrix OracleComp
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSelfKey GSWSampling Restriction Orbit High

abbrev Tape (d : ℕ) := Triangle.Index d → Bool × Bool
abbrev Table (q d : ℕ) := Triangle.Index d → Bool × Bool → ZMod q

variable {q d n l : ℕ} [NeZero q] (T : Table q d)

def Valid := ∀ u, T u (false,false) + T u (false,true) +
    T u (true,false) + T u (true,true) = 1

def move (w x : Bool × Bool) := (xor x.1 w.1, xor x.2 w.2)

def input (s : Fin d → Bool) (u : Triangle.Index d) :=
  (s (Half.pair u).1, s (Half.pair u).2)

def shuffle (s : Fin d → Bool) : Equiv.Perm (Tape d) where
  toFun w u := move (w u) (input s u)
  invFun w u := move (w u) (input s u)
  left_inv w := by funext u; simp [move]
  right_inv w := by funext u; simp [move]

def sign (x : Bool × Bool) : ZMod q := if x.1 = x.2 then 1 else -1

def deviation (s : Fin d → Bool) (w : Tape d) : Pivots q d :=
  fun u ↦ sign (input s u) * T u (w u)

def base (w : Tape d) : Pivots q d := fun u ↦ T u (w u)

def slope (w : Tape d) (i : Fin d) : Pivots q d := fun u ↦
  (if i = (Half.pair u).1 then T u (move (w u) (true,false)) + T u (w u) else 0) +
  (if i = (Half.pair u).2 then T u (move (w u) (false,true)) + T u (w u) else 0)

omit [NeZero q] in
theorem interpolation (h : Valid T) (s : Fin d → Bool) (w : Tape d) :
    (∑ i, (binaryEmbed s i : ZMod q) • slope T w i) + Triangle.signal 0 s +
      deviation T s (shuffle s w) = base T w := by
  funext u
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers u
  have hv := h (Triangle.rank i j hij)
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, slope,
    Half.pair_rank, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Triangle.signal_rank,
    deviation, shuffle, Equiv.coe_fn_mk, input, base]
  generalize w (Triangle.rank i j hij) = t
  obtain ⟨a,b⟩ := t
  cases hi : s i <;> cases hj : s j <;> cases a <;> cases b <;>
    simp [binaryEmbed, hi, hj, move, sign] <;> linear_combination hv

def quarter (q d : ℕ) : Table q d := fun _ t ↦ if t = (true,true) then 1 else 0

omit [NeZero q] in
theorem quarter_valid : Valid (quarter q d) := by intro u; simp [quarter]

omit [NeZero q] in
theorem quarter_error (s : Fin d → Bool) (w : Tape d) (u : Triangle.Index d) :
    deviation (quarter q d) s w u =
      if w u = (true,true) then sign (input s u) else 0 := by
  simp [deviation, quarter, mul_ite]

variable (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p

def linear : Pivots q d →ₗ[ZMod q] Sketch.Vec q (errorCount g n p) where
  toFun := spread e g p
  map_add' := spread_add e g p
  map_smul' r z := by
    have hs (x y : Fin n) : scalar e (r • z) x y = r * scalar e z x y := by
      unfold Orbit.scalar
      cases e.symm x <;> cases e.symm y <;> simp
    funext j
    rw [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    refine Fin.addCases (m := p) (n := GSWQuadraticPreimageGSW.columns g n) (fun _ ↦ ?_) (fun c ↦ ?_) j
    · simp [spread]
    cases hc : (GSWQuadraticPreimageGSW.fullLayout g n).coordinate c <;>
      simp [spread, hc, hs]
    ring

def offset (w : Tape d) : Masks q d M := fun i ↦ spread e g p (slope T w i)

theorem translated (h : Valid T) (s : Fin d → Bool) (w : Tape d) :
    vecMul (binaryEmbed s) (offset T e g p w) + internal e g p s +
      spread e g p (deviation T s (shuffle s w)) = spread e g p (base T w) := by
  have ht := congrArg (linear e g p) (interpolation T h s w)
  simp only [map_add, map_sum, map_smul] at ht
  rw [← phase]
  have hs : vecMul (binaryEmbed s) (offset T e g p w) =
      ∑ i, (binaryEmbed s i : ZMod q) • linear e g p (slope T w i) := by
    funext j
    rw [Finset.sum_apply]
    rfl
  rw [hs]
  exact ht

end FormalProof4FHE.LWE.GSWOneCircular.Corner
