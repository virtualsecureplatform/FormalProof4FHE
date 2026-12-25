module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPbsPower

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPbsVector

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

open WhirNativeFractionPbsPower (poly poly_append geo negative segment sourceAt signs flat cut)
variable (a : Memory)

def coeff (x : Linear m) := eval a x.row.aux
def vector (b : Block m) := b.rows.map (coeff a)
def uniform (w : State m n) (v : K) := ∀ h i, coeff a (w h i) = v

theorem const_eq (x : K) : coeff a (constant (m := m) x) = 0 := rfl
theorem cell_eq (x) : coeff a (cell (m := m) x) = -pad a x.off := by
  simp only [coeff,cell,eval_scaled,eval_block,neg_one_mul]

theorem add_eq (x y : Linear m) : coeff a (add x y) = coeff a x + coeff a y :=
  eval_append ..

theorem scale_eq (v : K) (x : Linear m) : coeff a (scale v x) = v * coeff a x :=
  eval_scaled ..

theorem sub_eq (x y : Linear m) : coeff a (sub x y) = coeff a x - coeff a y := by
  rw [sub,add_eq,scale_eq,neg_one_mul,sub_eq_add_neg]

theorem total_eq (f : Fin n → Linear m) : coeff a (total f) = ∑ i, coeff a (f i) :=
  eval_joined ..

def literals (src : Fin n → Wire m) := ∀ i, ∃ y, src i = .literal y

theorem inc_zero {src : Fin n → Wire m} (h : literals src)
    (bits : ℕ) (key : Key n l) (b : Bool) (i : Fin n) :
    coeff a (increment bits key (fun j => source (src j)) b i) = 0 := by
  rw [increment,total_eq]
  apply Finset.sum_eq_zero
  intro j _
  rw [convolution,total_eq]
  apply Finset.sum_eq_zero
  intro k _
  obtain ⟨y,r⟩ := h k
  simp only [r,source,digit,scale_eq,const_eq,mul_zero]

variable {w : State m n} {v : K}

theorem rotated (h : uniform a w v) (e : ℕ) (he : e < 2*n) (b : Bool) (i : Fin n) :
    coeff a (rotation e (w b) i) = if negative n e i.val then -v else v := by
  rw [rotation,total_eq]
  have each (j : Fin n) :
      (let t := (j.val+e) % (2*n)
       coeff a (if t < n then if i.val = t then w b j else constant 0
         else if i.val+n = t then scale (-1) (w b j) else constant 0)) =
      if j = sourceAt e i then if negative n e i.val then -v else v else 0 := by
    rw [← signs e he i j v]
    dsimp only
    split_ifs <;> simp only [scale_eq,neg_one_mul,h b j,const_eq]
  simp only [each,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem delta (h : uniform a w v) (e : ℕ) (he : e < 2*n) (b : Bool) (i : Fin n) :
    coeff a (difference e w b i) = if negative n e i.val then -2*v else 0 := by
  rw [difference,sub_eq,rotated a h e he,h]
  split <;> ring

theorem nextState (h : uniform a w v) {src : Bool → Fin n → Wire m}
    (pub : ∀ b, literals (src b)) (bits : ℕ) (key : NativeBlindRotation.Control goldilocksModulus n l) :
    uniform a (update bits key w (fun b i => source (src b i))) v := by
  intro b i
  simp only [update,add_eq,h b i,inc_zero a (pub true),inc_zero a (pub false),add_zero]

theorem biased (h : uniform a w v) : uniform a (bias w) v := by
  intro b i
  unfold bias
  split <;> simp only [add_eq,const_eq,h b i,add_zero]

theorem concat (x y : Block m) : vector a (join x y) = vector a x ++ vector a y :=
  List.map_append

theorem equation (x y : Linear m) :
    vector a (equate x y) = [coeff a x - coeff a y] := by
  change [coeff a (sub x y)] = _
  rw [sub_eq]

theorem literal (x : Linear m) {u : Wire m} (lit : ∃ y, u = .literal y) :
    vector a (emit x u) = [coeff a x] := by
  obtain ⟨y,rfl⟩ := lit
  rw [emit,equation,const_eq,sub_zero]

theorem flatten (f : Fin n → Block m) (u : Fin n → K)
    (h : ∀ i, vector a (f i) = [u i]) : vector a (batch f) = List.ofFn u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := ih (fun i => f i.succ) (fun i => u i.succ) (fun i => h i.succ)
    rw [List.ofFn_succ]
    simp only [vector,batch] at h tail ⊢
    rw [List.ofFn_succ,List.flatMap_cons,List.map_append,h,tail]
    rfl

theorem twins (f : Bool → Fin n → Block m) (u : Fin n → K)
    (h : ∀ b i, vector a (f b i) = [u i]) :
    vector a (both f) = List.ofFn u ++ List.ofFn u := by
  rw [both,concat,flatten _ _ _ (h false),flatten _ _ _ (h true)]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPbsVector
