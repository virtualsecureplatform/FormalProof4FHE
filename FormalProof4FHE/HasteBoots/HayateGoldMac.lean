module
public import FormalProof4FHE.HasteBoots.HayateGoldScalar

@[expose] public section
/-! The direct and wrapped arrays of Ext6Acc160. A single invariant
tracks the represented sextic and bounds the integer total before
reduction, even when each input limb is u64::MAX. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Lazy

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

open HayateSwitch.Wire (Sextic value)

structure Buffer where
  u : Fin 6 → Acc
  w : Fin 5 → Acc

def empty : Buffer := ⟨fun _ => (0,0),fun _ => (0,0)⟩

def Buffer.top (s : Buffer) (k : Fin 6) : Acc :=
  if h : k.val < 5 then s.w ⟨k.val,h⟩ else (0,0)

def mac (s : Buffer) (a b : Sextic) : Buffer :=
  ⟨fun k => addTerms a b (s.u k) (direct k),
    fun j => addTerms a b (s.w j) (wrapped j.castSucc)⟩

def total (s : Buffer) (k : Fin 6) :=
  if h : k.val < 5 then merge (s.u k) (seven (s.w ⟨k.val,h⟩)) else s.u k

def output (s : Buffer) : Sextic := fun k => finish (total s k)

def Represents (s : Buffer) (n : ℕ) (v : K) : Prop :=
  ∀ k, ∃ x y : ℕ, Holds (s.u k) x ∧ Holds (s.top k) y ∧
    x + y*7 ≤ n * (36 * 2^128) ∧ (↑(x+y*7 : ℕ) : Goldilocks) = basis.equivFun v k

theorem empty_ok : Represents empty 0 0 := by
  intro k
  refine ⟨0,0,zero,?_,le_rfl,?_⟩
  · unfold Buffer.top
    split <;> exact zero
  · simp

theorem top_mac (s : Buffer) (a b : Sextic) (k : Fin 6) :
    (mac s a b).top k = addTerms a b (s.top k) (wrapped k) := by
  by_cases lt : k.val < 5
  · simp only [Buffer.top,lt,dite_true,mac]
    rfl
  · have e : k = 5 := Fin.ext (by simp; omega)
    subst k
    rfl

variable {s : Buffer} {n : ℕ} {v : K}

theorem Represents.next (h : Represents s n v) (lt : n < 2^20) (a b : Sextic) :
    Represents (mac s a b) (n+1) (v+value a*value b) := by
  intro k
  obtain ⟨x,y,hu,hw,bound,hv⟩ := h k
  have hp := convolution_bound a b k
  have eq : (x + coeff a b (direct k)) + (y + coeff a b (wrapped k))*7 =
      (x+y*7) + convolution a b k := by unfold convolution; omega
  refine ⟨x+coeff a b (direct k),y+coeff a b (wrapped k),?_,?_,?_,?_⟩
  · exact terms_ok _ _ _ hu (by unfold convolution at hp; omega)
  · rw [top_mac]
    exact terms_ok _ _ _ hw (by unfold convolution at hp; omega)
  · rw [eq,Nat.succ_mul]
    exact Nat.add_le_add bound hp
  · rw [eq,Nat.cast_add,hv,convolution_eq,map_add,Pi.add_apply]

theorem Represents.total (h : Represents s n v) (cap : n ≤ 2^20) (k : Fin 6) :
    ∃ m : ℕ, Holds (total s k) m ∧ m < 2^154 ∧
      (m : Goldilocks) = basis.equivFun v k := by
  obtain ⟨x,y,hu,hw,bound,hv⟩ := h k
  refine ⟨x+y*7,?_,by omega,hv⟩
  unfold Lazy.total
  unfold Buffer.top at hw
  split
  next lt =>
    rw [dite_eq_left lt] at hw
    exact hu.merge (hw.seven (by omega)) (by omega)
  next ge =>
    rw [dite_eq_right ge] at hw
    have e : 0 = y := hw.2.2
    rw [← e]
    exact hu

theorem Represents.output (h : Represents s n v) (cap : n ≤ 2^20) :
    value (output s) = v := by
  apply basis.equivFun.injective
  rw [value,LinearEquiv.apply_symm_apply]
  funext k
  obtain ⟨m,hm,lt,e⟩ := h.total cap k
  exact (hm.finish (by omega)).trans e


end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Lazy
