module
public import FormalProof4FHE.TFHE.PBSSignedList
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

/-- Any nonzero residue modulo four supplies a shift by four over the
actual sixteen-bit mask ring, even if the residue is even. -/
theorem scale (x : Z) (h : residue x ≠ 0) : ∃ u : Z, u * x = 4 := by
  have hu (k : ℕ) (hk : ¬ 2 ∣ k) : IsUnit (k:Z) := by
    apply red_unit
    exact fun hh => hk ((ZMod.natCast_eq_zero_iff _ _).mp ((map_natCast red k).symm.trans hh))
  have hx : ((x.val:ℕ):Z) = x := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt x.isLt])
  have ht : ¬4 ∣ x.val := by
    intro hh
    apply h
    rw [←hx,map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hh
  by_cases he : 2 ∣ x.val
  · obtain ⟨a,ha⟩ := hu (x.val/2) (by omega) |>.exists_left_inv
    have hh : (2:Z)*((x.val/2:ℕ):Z) = x := by
      rw [← Nat.cast_ofNat (n := 2),←Nat.cast_mul,Nat.mul_div_cancel' he,hx]
    refine ⟨2*a,?_⟩
    calc
      _ = 2*a * (2*((x.val/2:ℕ):Z)) := by rw [hh]
      _ = 4 * (a*((x.val/2:ℕ):Z)) := by ring
      _ = 4 := by rw [ha,mul_one]
  have hh := hu _ he
  rw [hx] at hh
  obtain ⟨a,ha⟩ := hh.exists_left_inv
  exact ⟨4*a,by rw [mul_assoc,ha,mul_one]⟩

theorem vanishes (cs : List Cipher) (x : Cipher) (h : ¬ Stride.Shiftable ⟨cs,x⟩) :
    ∀ d, nullOn cs d → marks x d = 0 := by
  intro d hd
  by_contra hn
  obtain ⟨u,hu⟩ := scale _ hn
  apply h
  refine ⟨History.adjust 0 d u,fun c hc => ?_,?_⟩
  · rw [linear,hd c hc,mul_zero,add_zero]
    simp [coeff]
  change coeff x _ = 4
  rw [linear,show coeff x 0 = 0 by simp [coeff],zero_add,hu]

def fourLinear (f : Fingerprint) : Prop :=
  ∀ d e u, f (History.adjust d e u) = f d + residue u * f e

/-- Two bits per prior query distinguish the residue functionals
that vanish on the common nullspace. No earlier unit pivots are needed. -/
theorem probe4 (cs : List Cipher) (n : ℕ) (hn : cs.length ≤ n) :
    ∃ E : Fin n → Direction, ∀ f, fourLinear f →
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

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
