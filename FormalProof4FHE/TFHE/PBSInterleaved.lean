module

public import FormalProof4FHE.TFHE.PBSBinary
public import FormalProof4FHE.TFHE.PBSRadix

@[expose] public section

/-!
# A reference interleaved FFT library for the conventional PBS

Key generation multiplies the mask on the left by the key on the right.
The CMUX loop visits the mask rows then the body rows. Within each group
it visits digits from most to least significant. Its first row initializes
the accumulator without a separate addition. Both calls use the packed
five-pass transform and the biased round-to-nearest conversion.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

variable {p : Params} {conv : Conversion} {d : ℕ}

namespace Engine

variable (f : Engine)
variable {ι : Type*} [DecidableEq ι]

/-- The last element of the list is the first row multiplied. -/
def dot (x y : ι → ℂ) : List ι → ℂ
  | [] => 0
  | i :: l =>
    if l.isEmpty then f.cmul (x i) (y i)
    else f.pair (dot x y l + f.cmul (x i) (y i))

/-- The formal row index uses the least significant digit first. -/
def reversedRows (p : Params) : List (Row p) :=
  (List.finRange p.levels).map (Prod.mk true) ++
    (List.finRange p.levels).map (Prod.mk false)

theorem reversedRows_unique (p : Params) : (reversedRows p).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map (by intro i j h; exact (Prod.mk.inj h).2),
    (List.nodup_finRange _).map (by intro i j h; exact (Prod.mk.inj h).2), ?_⟩
  intro a ha b hb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  simp

theorem reversedRows_all (p : Params) : (reversedRows p).toFinset = Finset.univ := by
  ext ⟨b,i⟩
  cases b <;> simp [reversedRows, List.mem_finRange]

def single (key mask : Poly) : Packed :=
  fun k => f.cmul (f.encode mask k) (f.encode key k)

def batch (a b : Row p → Poly) : Packed :=
  fun k => f.dot (fun i => f.encode (a i) k) (fun i => f.encode (b i) k) (reversedRows p)

def library (p : Params) : Library p where
  mul key mask j := convert (f.decode (f.single key mask) j)
  fused a b j := convert (f.decode (f.batch a b) j)

end Engine

namespace Arithmetic

open Engine

variable (f : Arithmetic)
variable {ι : Type*} [DecidableEq ι]

theorem first_error (x y : ℂ) :
    ‖f.cmul x y - x*y‖ ≤ dotTol * (‖x‖*‖y‖) :=
  (f.cmul_error x y).trans (mul_le_mul_of_nonneg_right (by norm_num [dotTol,u]) (by positivity))

theorem dot_ok (x y : ι → ℂ) (l : List ι) (h : l.Nodup) :
    Accumulate dotTol x y l.toFinset (f.dot x y l) := by
  induction l with
  | nil => simpa only [List.toFinset_nil, dot] using
      (Accumulate.start : Accumulate dotTol x y ∅ 0)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons]
    refine Accumulate.next i (by simpa using hi) (ih hl) ?_
    cases l with
    | nil => simpa only [dot, List.isEmpty_nil, ite_true, norm_zero, zero_add]
        using f.first_error (x i) (y i)
    | cons a l =>
      rw [dot, List.isEmpty_cons, ite_eq_right (by decide : ¬false = true)]
      exact f.dot_error _ _ _

def singleCall (p : Params) (conv : Conversion) (key mask : Poly) (j : Index) :
    Call (fun _ : Unit => key) (fun _ => mask) j ((f.library p).mul key mask j) conv where
  x _ := f.encode key
  y _ := f.encode mask
  z := f.single key mask
  result := f.decode (f.single key mask) j
  left _ := f.encode_ok _
  right _ := f.encode_ok _
  accumulate k := by
    rw [show (Finset.univ : Finset Unit) = insert () ∅ by decide]
    refine Accumulate.next () (by simp) .start ?_
    rw [zero_add, norm_zero, zero_add, mul_comm (f.encode key k),
      mul_comm ‖f.encode key k‖]
    exact f.first_error _ _
  inverse := f.decode_ok _ _
  convert _ := convert_error _ _

def batchCall (conv : Conversion) (a b : Row p → Poly) (j : Index) :
    Call a b j ((f.library p).fused a b j) conv where
  x i := f.encode (a i)
  y i := f.encode (b i)
  z := f.batch a b
  result := f.decode (f.batch a b) j
  left _ := f.encode_ok _
  right _ := f.encode_ok _
  accumulate k := by
    rw [← reversedRows_all p]
    exact f.dot_ok _ _ _ (reversedRows_unique _)
  inverse := f.decode_ok _ _
  convert _ := convert_error _ _

theorem library_local (p : Params) (conv : Conversion) : Local (f.library p) conv where
  single key mask _ _ j := ⟨f.singleCall p conv key mask j⟩
  batch a b _ _ j := ⟨f.batchCall conv a b j⟩

theorem library_accurate (h : supportsStockham p d = true) :
    Accurate (f.library p) (1/2^d) conv :=
  (f.library_local p conv).accurate h

end Arithmetic

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
