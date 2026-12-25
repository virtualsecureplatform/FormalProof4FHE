module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPbsEnd

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPbsRun

open WhirGoldFour (K)
open WhirOtp (Memory pad eval eval_block eval_scaled eval_joined)
open WhirStageWeights (eval_append)
open WhirAuxBuilder (Linear constant cell add scale total)
open WhirRadixRows (sub digit)
open WhirPbsEmit (Block Wire source join batch emit equate)
open WhirPbsCompiler (both Layout rounds finish compile)
open WhirPbsRows (State increment convolution Key)
open WhirPbsRotation (rotation difference update bias)
open WhirPbsRelation (Claim)
open NativeFields (goldilocksModulus)
open NativeBlindRotation (Controls)
noncomputable section

variable {m n l : ℕ}

open WhirNativeFractionPbsPower (poly poly_append geo negative segment flat cut)
open WhirNativeFractionPbsVector (coeff vector uniform literals inc_zero delta nextState biased
  concat equation literal flatten twins const_eq scale_eq add_eq)
variable (a : Memory) (z : K)

open WhirNativeFractionPbsEnd (stepRows stepSize stepPoly Public prepend last)

def endValue (n d : ℕ) := geo z n - z^(n+d)
def factor (n e : ℕ) := (1+z^n) * (2 * segment z n e)
def run (n d : ℕ) : List ℕ → K
  | [] => endValue z n d
  | e::xs => factor z n e + z^(4*n) * run n d xs

def leading (n : ℕ) := -((1+z^n) * z^(2*n) * geo z n)
def result (n d : ℕ) (es : List ℕ) :=
  leading z n + z^(4*n) * run z n d es.tail

variable {u : Layout m n} (pub : Public a u) (bits : ℕ)
    {d : ℕ} (fin : State m n → Block m)
    (tail : ∀ w, uniform a w (-pad a 0) →
      poly z (vector a (fin w)) = endValue z n d * pad a 0)

def program (u : Layout m n) (bits : ℕ) (fin : State m n → Block m)
    (xs : Controls goldilocksModulus n l) (j : ℕ) (w : State m n) :=
  let br := rounds u bits xs j w
  vector a (join br.1 (fin br.2))

include pub in
theorem cons (x : NativeBlindRotation.Control goldilocksModulus n l × ℕ)
    (xs : Controls goldilocksModulus n l) (j : ℕ)
    {w : State m n} {v : K} (same : uniform a w v) (he : x.2 < 2*n) :
    poly z (program a u bits fin (x::xs) j w) =
      (1+z^n) * (segment z n x.2 * (-2*v) + z^(2*n) * (geo z n * (-pad a 0-v))) +
        z^(4*n) * poly z (program a u bits fin xs (j+1) (u.state j)) := by
  obtain ⟨key,e⟩ := x
  simp only [program,concat]
  rw [prepend a pub bits j e key xs same he,List.append_assoc,poly_append,stepSize,stepPoly _ _ he]
  rw [rounds]

include pub tail in
theorem recursor (xs : Controls goldilocksModulus n l) (j : ℕ)
    {w : State m n} (same : uniform a w (-pad a 0)) (bound : ∀ x ∈ xs, x.2 < 2*n) :
    poly z (program a u bits fin xs j w) = run z n d (xs.map Prod.snd) * pad a 0 := by
  induction xs generalizing j w with
  | nil =>
    simp only [program,rounds,concat,List.map_nil,run]
    exact tail _ same
  | cons x xs ih =>
    rw [cons a z pub bits fin x xs j same (bound _ List.mem_cons_self),
      ih _ (pub.outputs j) (fun y h => bound y (List.mem_cons_of_mem x h)),List.map_cons,run,factor]
    ring

include pub tail in
theorem first (xs : Controls goldilocksModulus n l) (nonempty : xs ≠ [])
    {w : State m n} (same : uniform a w 0) (bound : ∀ x ∈ xs, x.2 < 2*n) :
    poly z (program a u bits fin xs 0 w) = result z n d (xs.map Prod.snd) * pad a 0 := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [cons a z pub bits fin x xs _ same (bound _ List.mem_cons_self),
      recursor a z pub bits fin tail xs _ (pub.outputs 0)
        (fun y h => bound y (List.mem_cons_of_mem x h)),List.map_cons,result,List.tail_cons,leading]
    ring

def rotations (x : Claim) :=
  let _ := x.nz
  List.ofFn (NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2).rotations

theorem publicEq (x : Claim) (u : Layout m x.n) (ok : Public a u)
    (always : u.skipZero = false) (nz : x.d ≠ 0) :
    poly z (vector a (compile x u)) = result z x.n x.d (rotations x) * pad a 0 := by
  let _ := x.nz
  let front := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  let xs := NativePBS.controls x.key front
  let final := fun w => finish x.ksBits x.key.switching x.shape (bias w) x.output u.finalDigits
  have bill (w) (hw : uniform a w (-pad a 0)) :
      poly z (vector a (final w)) = endValue z x.n x.d * pad a 0 :=
    last a z _ _ _ _ _ ok.finalDigits hw
  have nn : xs ≠ [] := fun empty => nz (by
    have h := congrArg List.length empty
    simpa only [xs,NativePBS.controls,List.length_ofFn,List.length_nil] using h)
  have bound : ∀ y ∈ xs, y.2 < 2*x.n := by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact NativePublic.frontend_rotation_lt x.stride x.input.1 x.input.2 (NeZero.pos x.n) i
  have same : uniform a (WhirPbsRotation.initial (m := m) (NativePBS.initial front)) 0 :=
    fun _ _ => rfl
  have eq := first a z ok x.brBits final bill xs nn same bound
  have es : xs.map Prod.snd = rotations x := by
    simp only [xs,NativePBS.controls,List.map_ofFn,Function.comp_def,front,rotations]
  rw [es] at eq
  simp only [compile,WhirPbsRelation.schedule,always,Bool.false_eq_true,ite_false]
  exact eq

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPbsRun
