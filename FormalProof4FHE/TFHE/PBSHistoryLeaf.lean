module
public import FormalProof4FHE.TFHE.PBSHistoryRepeat
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit
variable {n : ℕ}
abbrev Offsets := Fin 8 → Fin 1024
def stepIn (y : Offsets) (i : Suffix) : Word :=
  ⟨1048576 * (y ⟨i.val % 8,by omega⟩).val,by omega⟩

def moveInput (j : Fin n) (y : Offsets) : MasksIn n :=
  fun k => (0,if k = j then stepIn y else 0)

def smallSum (m : MasksIn n) (a b : Fin n) :=
  ∀ i, Dormant.small 131072 (-((m a).2 i).val - (((m b).2 i).val:ℤ))

theorem change_input (m : MasksIn n) (a b : Fin n) (y : Offsets) (i : Fin 8) :
    let l : Suffix := ⟨i.val,by change _ < 394; omega⟩
    ((((m + moveInput a y) b).2 l).val:ℤ) ≡
      ((m b).2 l).val + (if b = a then (1048576:ℤ)*(y i).val else 0) [ZMOD 2^32] := by
  intro l
  have hi : (⟨l.val % 8,by omega⟩ : Fin 8) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [moveInput,Pi.add_apply,Prod.snd_add]
  by_cases hb : b = a
  · simp only [hb,ite_true,Fin.val_add,stepIn,hi,Int.ModEq]
    omega
  simp [hb]

theorem small_bound (a b : Fin n) :
    (uniform (MasksIn n)).real {m | smallSum m a b} ≤ 1/2^80 := by
  rw [uniform_mean]
  apply perm_bound _ (fun y => Equiv.addRight (moveInput a y))
  intro m
  apply Dormant.unique_average
  · intro y z hy hz
    funext i
    apply Fin.ext
    let l : Suffix := ⟨i.val,by change _ < 394; omega⟩
    obtain ⟨u,hu,he⟩ := hy l
    obtain ⟨v,hv,hf⟩ := hz l
    have e (w : Offsets) :
        -((((m + moveInput a w) a).2 l).val:ℤ) - (((m + moveInput a w) b).2 l).val ≡
        -((((m a).2 l).val:ℤ) + 1048576 * (w i).val) -
          ((((m b).2 l).val:ℤ) + (if b = a then (1048576:ℤ)*(w i).val else 0)) [ZMOD 2^32] := by
      have h := change_input m a a w i
      simp only [ite_true] at h
      exact h.neg.sub (change_input m a b w i)
    have h₁ := (e y).symm.trans he
    have h₂ := (e z).symm.trans hf
    rw [abs_le] at hu hv
    by_cases h : b = a <;> norm_num [Int.ModEq,h] at h₁ h₂ <;> omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  decide

theorem inactive_small (s : Setup stock) (m : MasksIn n) (a b : Fin n)
    (x y : Bool) (e f : Word)
    (h : ¬ active (Native.combine .nand (encrypt s (rightMask (m a)) x e)
      (encrypt s (rightMask (m b)) y f))) : smallSum m a b := by
  intro i
  have ht := inactive_range _ h i
  have he := combine_eq .nand (encrypt s (rightMask (m a)) x e)
    (encrypt s (rightMask (m b)) y f) (some (rear i))
  rw [encrypt_rear,encrypt_rear] at he
  let z := Native.combine .nand (encrypt s (rightMask (m a)) x e) (encrypt s (rightMask (m b)) y f)
  let u : ℤ := (z (some (rear i))).toNat
  have hl := (z (some (rear i))).isLt
  have hz : u ≡ -(((m a).2 i).val:ℤ) - (((m b).2 i).val:ℤ) [ZMOD 2^32] := by
    norm_num [Gate.form,Native.unsigned,rightMask,Int.ModEq] at he
    unfold u z
    norm_num [Int.ModEq,rightMask]
    omega
  by_cases hu : u < 131072
  · exact ⟨u,by rw [abs_le]; unfold u at *; omega,hz.symm⟩
  refine ⟨u-2^32,?_,hz.symm.trans ?_⟩
  · rw [abs_le]
    unfold u z at *
    omega
  norm_num [Int.ModEq]

def direct (os : List Op) (o : Op) := os.length ≤ o.1 ∧ os.length ≤ o.2
def silent (m : MasksIn (n+1)) : List Op → Prop
  | [] => False
  | o::os => silent m os ∨ (direct os o ∧
    smallSum m (Fin.ofNat (n+1) (o.1-os.length)) (Fin.ofNat (n+1) (o.2-os.length)))

theorem silent_bound (os : List Op) :
    (uniform (MasksIn (n+1))).real {m | silent m os} ≤ os.length * (1/2^80) := by
  induction os with
  | nil => simp [silent]
  | cons o os ih =>
    have hs := small_bound (Fin.ofNat (n+1) (o.1-os.length)) (Fin.ofNat (n+1) (o.2-os.length))
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih hs).trans (by rw [List.length_cons,Nat.cast_succ]; exact le_of_eq (by ring))))
    intro m hm
    change silent m (o::os) at hm
    rw [silent] at hm
    exact hm.imp_right And.right

theorem raw_input (input : ℕ → Cipher) (os : List Op) (i : ℕ) (h : os.length ≤ i) :
    tree input os i = .leaf (input (i-os.length)) := by
  induction os generalizing i with
  | nil => rfl
  | cons o os ih =>
    rw [List.length_cons] at h
    cases i with
    | zero => omega
    | succ i =>
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih i (by omega)

variable (t : Twiddles) (bits : Fin (n+1) → Bool)

theorem leaf_raw (k : Secret) (m : Inputs (n+1)) (os : List Op) (o : Op)
    (h : direct os o) (w : Sample) (hg : ¬ rawTest (secret k) t (Shared.Circuit.source bits) (inputs bits k m) os o w) :
    smallSum m.1 (Fin.ofNat (n+1) (o.1-os.length)) (Fin.ofNat (n+1) (o.2-os.length)) := by
  let u := o.1 - os.length
  let v := o.2 - os.length
  let f := inputs bits k m
  have hb : second (decide (o.1 = o.2)) (tree f os o.1) (tree f os o.2) =
      tree f os o.2 := by by_cases hh : o.1 = o.2 <;> simp [second,hh]
  have hn : ¬ active (Native.combine .nand (f u) (f v)) := by
    intro ha
    apply hg
    unfold rawTest tested allowed
    rw [hb,raw_input _ _ _ h.1,raw_input _ _ _ h.2]
    exact Or.inl ⟨available _ ha,Or.inr ⟨trivial,Or.inr trivial⟩⟩
  exact inactive_small (secret k) m.1 (Fin.ofNat (n+1) u) (Fin.ofNat (n+1) v)
    (Shared.Circuit.source bits u) (Shared.Circuit.source bits v)
    (m.2 (Fin.ofNat (n+1) u)) (m.2 (Fin.ofNat (n+1) v)) hn

theorem leaf_test (k : Secret) (m : Inputs (n+1)) (os : List Op) (o : Op)
    (h : direct os o) (w : Sample) (hg : ¬ test (secret k) t (Shared.Circuit.source bits) (inputs bits k m) os o w) :
    smallSum m.1 (Fin.ofNat (n+1) (o.1-os.length)) (Fin.ofNat (n+1) (o.2-os.length)) := by
  unfold test ordered at hg
  split at hg
  · have he := leaf_raw t bits k m os o.swap ⟨h.2,h.1⟩ w hg
    intro i
    simpa only [sub_eq_add_neg,add_comm,Prod.fst_swap,Prod.snd_swap] using he i
  exact leaf_raw t bits k m os o h w hg

end Circuit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
