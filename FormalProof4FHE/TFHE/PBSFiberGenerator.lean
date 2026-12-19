module
public import FormalProof4FHE.TFHE.PBSFiberList
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

def nullOn (cs : List Cipher) (d : Direction) := ∀ c ∈ cs, coeff c d = 0

theorem adjust_null {cs : List Cipher} {d e : Direction}
    (hd : nullOn cs d) (he : nullOn cs e) (u : Z) : nullOn cs (History.adjust d e u) := by
  intro c hc
  rw [linear,hd _ hc,he _ hc,mul_zero,zero_add]

/-- The possible responses of one row on the earlier nullspace
form a cyclic subgroup. This includes singular and zero responses. -/
theorem generator (cs : List Cipher) (a : Cipher) :
    ∃ e, nullOn cs e ∧ ∀ d, nullOn cs d → ∃ u : Z, coeff a d = u * coeff a e := by
  classical
  let P := fun n : ℕ => 0 < n ∧ ∃ e, nullOn cs e ∧ coeff a e = (n:Z)
  have hx : ∃ n, P n := by
    refine ⟨65536,by decide,0,fun c _ => ?_,?_⟩
    · simp [coeff]
    rw [show ((65536:ℕ):Z) = 0 by decide]
    simp [coeff]
  let r := Nat.find hx
  obtain ⟨hr,e,he,heq⟩ := (show P r from Nat.find_spec hx)
  refine ⟨e,he,fun d hd => ?_⟩
  let x := (coeff a d).val
  have hc : (x:Z) = coeff a d := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (coeff a d).isLt])
  have hs : ((x%r:ℕ):Z) + ((x/r:ℕ):Z) * coeff a e = coeff a d := by
    rw [heq,mul_comm,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,hc]
  have hz : x%r = 0 := by
    by_contra h
    apply (Nat.find_min hx (show x%r < r from Nat.mod_lt _ hr))
    refine ⟨Nat.pos_of_ne_zero h,_,adjust_null hd he (-((x/r:ℕ):Z)),?_⟩
    rw [linear,neg_mul,← sub_eq_add_neg]
    exact sub_eq_iff_eq_add.mpr hs.symm
  rw [hz,Nat.cast_zero,zero_add] at hs
  exact ⟨_,hs.symm⟩

def linearBit (f : Direction → ZMod 2) : Prop :=
  ∀ d e u, f (History.adjust d e u) = f d + red u * f e

/-- At most one bit per prior query distinguishes binary functionals
that vanish on the common nullspace. No earlier unit pivots are needed. -/
theorem probes (cs : List Cipher) (n : ℕ) (hn : cs.length ≤ n) :
    ∃ E : Fin n → Direction, ∀ f, linearBit f →
      (∀ d, nullOn cs d → f d = 0) → (∀ j, f (E j) = 0) → ∀ d, f d = 0 := by
  induction cs generalizing n with
  | nil => exact ⟨0, fun _ _ h _ d => h d (by simp [nullOn])⟩
  | cons a cs ih =>
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n (by omega)
      obtain ⟨e,he,hu⟩ := generator cs a
      refine ⟨Fin.cons e v,fun f hf hz h => hv f hf ?_ ?_⟩
      · intro d hd
        obtain ⟨u,heq⟩ := hu d hd
        have ht : nullOn (a::cs) (History.adjust d e (-u)) := by
          rw [nullOn,List.forall_mem_cons]
          exact ⟨by rw [linear,heq,neg_mul,add_neg_cancel],adjust_null hd he _⟩
        have hb := hz _ ht
        have h₀ : f e = 0 := by simpa using h 0
        rwa [hf,h₀,mul_zero,add_zero] at hb
      intro j
      simpa using h j.succ

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
