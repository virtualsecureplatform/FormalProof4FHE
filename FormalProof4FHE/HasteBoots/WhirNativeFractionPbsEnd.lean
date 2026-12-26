module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPbsVector

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPbsEnd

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

/-- Final digit checks read the negative nonce, the switched mask is
public and the last equation also reads the accumulator body. -/
theorem finishVector {d : ℕ} [NeZero n] {w : State m n} {v : K}
    (bits : ℕ) (key : Key n l) (h : d ≤ n)
    (out : WhirPbsRows.Ciphertext d) (src : Fin n → Wire m)
    (pub : literals src) (same : uniform a w v) :
    vector a (finish bits key h w out src) =
      List.ofFn (fun _ : Fin n => -v) ++ (List.ofFn (fun _ : Fin d => (0 : K)) ++ [v]) := by
  rw [finish,concat,concat]
  congr 1
  · apply flatten
    intro i
    rw [literal a _ (pub i),scale_eq,same,neg_one_mul]
  congr 1
  · apply flatten
    intro i
    split <;> rw [equation,inc_zero a pub,const_eq,sub_zero]
  · rw [equation,add_eq,inc_zero a pub,same,const_eq,zero_add,sub_zero]

theorem last {d : ℕ} [NeZero n] {w : State m n} (bits : ℕ) (key : Key n l) (h : d ≤ n)
    (out : WhirPbsRows.Ciphertext d) (src : Fin n → Wire m)
    (pub : literals src) (same : uniform a w (-pad a 0)) :
    poly z (vector a (finish bits key h (bias w) out src)) =
      (geo z n - z^(n+d)) * pad a 0 := by
  rw [finishVector a bits key h out src pub (biased a same),poly_append,poly_append,
    flat,flat,List.length_ofFn,List.length_ofFn,poly,poly,pow_add]
  ring

theorem paired (u : Fin n → K) :
    poly z (List.ofFn u ++ List.ofFn u) = (1+z^n) * poly z (List.ofFn u) := by
  rw [poly_append,List.length_ofFn]
  ring

def digitRows (n e : ℕ) (v : K) :=
  List.ofFn (fun i : Fin n => if negative n e i.val then -2*v else 0)

def stepRows (n e : ℕ) (v b : K) :=
  let x := digitRows n e v
  let y := List.ofFn (fun _ : Fin n => b-v)
  (x ++ x) ++ (y ++ y)

theorem stepSize (n e : ℕ) (v b : K) : (stepRows n e v b).length = 4*n := by
  simp only [stepRows,digitRows,List.length_append,List.length_ofFn]
  omega

theorem stepPoly (e : ℕ) (he : e < 2*n) (v b : K) :
    poly z (stepRows n e v b) =
      (1+z^n) * (segment z n e * (-2*v) + z^(2*n) * (geo z n * (b-v))) := by
  simp only [stepRows,digitRows]
  rw [poly_append,paired,paired,cut _ _ _ he,flat,List.length_append,List.length_ofFn,
    two_mul]
  ring

structure Public (u : Layout m n) : Prop where
  inputs : ∀ j b, literals (u.digits j b)
  outputs : ∀ j, uniform a (u.state j) (-pad a 0)
  finalDigits : literals u.finalDigits

theorem prepend {u : Layout m n} (pub : Public a u) (bits j e : ℕ)
    (key : NativeBlindRotation.Control goldilocksModulus n l)
    (xs : Controls goldilocksModulus n l)
    {w : State m n} {v : K} (same : uniform a w v) (he : e < 2*n) :
    vector a (rounds u bits ((key,e)::xs) j w).1 =
      stepRows n e v (-pad a 0) ++ (vector a (rounds u bits xs (j+1) (u.state j)).1) := by
  rw [rounds]
  simp only [concat,stepRows,digitRows, List.append_assoc]
  rw [twins a _ (fun i => if negative n e i.val then -2*v else 0) (by
    intro b i
    rw [literal a _ (pub.inputs j b i),delta a same e he])]
  rw [twins a _ (fun _ => -pad a 0 - v) (by
    intro b i
    rw [equation,pub.outputs j b i,nextState a same (pub.inputs j) bits key b i])]
  simp only [List.append_assoc]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPbsEnd
