module
public import FormalProof4FHE.TFHE.PBSRootedWire
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant
open Cone (Slice rename includeGate demand slice)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "J" => slice n os [Prod.fst o,Prod.snd o]
local notation "C" => Slice.code (slice n (o::os) [0])

theorem begins (v : Batch (n+1)) (h : Tilt.failure bits t d os v) :
    Tilt.failure bits t d (o::os) v := by
  obtain ⟨i,hi,hn⟩ := h
  exact ⟨i+1,Nat.succ_lt_succ hi,hn⟩

theorem origin (js : List ℕ) (v : Batch (n+1))
    (h : Tilt.failure bits t d (slice n os js).code v) :
    Tilt.failure bits t d os v := by
  induction os generalizing js with
  | nil => exact h
  | cons p ps ih =>
    have prev := ih (demand p js)
    by_cases hz : 0 ∈ js
    · have he := agrees (p::ps) bits t d js 0 hz v
      rw [Cone.slice,ite_eq_left hz,includeGate] at h he
      cases hf : Cone.find (slice n ps (demand p js)).code
          (rename (slice n ps (demand p js)) p) with
      | some j => rw [hf] at h;exact begins bits t d ps p v (prev h)
      | none =>
        rw [hf] at h he
        obtain ⟨i,hi,hn⟩ := h
        cases i with
        | zero => exact ⟨0,Nat.zero_lt_succ _,fun hh => hn (he.mpr hh)⟩
        | succ i => exact begins bits t d ps p v (prev ⟨i,Nat.lt_of_succ_lt_succ hi,hn⟩)
    rw [Cone.slice,ite_eq_right hz] at h
    exact begins bits t d ps p v (prev h)

theorem root (n : ℕ) : slice n (o::os) [0] = includeGate (slice n os [o.1,o.2]) o := by
  simp [Cone.slice,demand]
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
