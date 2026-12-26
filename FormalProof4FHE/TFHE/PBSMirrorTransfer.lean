module
public import FormalProof4FHE.TFHE.PBSMirrorBucket
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
def compatible (d e : ℕ) : Prop := Address.level e + 945/131072 ≤ Address.level d

theorem use42 : compatible 42 36 := by norm_num [compatible,Address.level]
theorem use55 : compatible 55 45 := by norm_num [compatible,Address.level]

variable {d e : ℕ} (k : Secret) (R : RingTape) (ct : Cipher) (r : RowWords)

def trialPair (e : ℕ) (u : LowFields) :=
  ∀ x : Tape stock, x none = 0 → raw x = r →
    Address.large k R ct e u x ∨ Address.large k R ct e (mirror u) x

theorem transfer (h : compatible d e) (v u : Vector)
    (hs : ∀ x : Tape stock, x none = 0 → raw x = r →
      Address.large k R ct d (fields (v + Stride.floor4 u)) x) :
    trialPair k R ct r e (fields (Stride.floor4 v + u)) := by
  intro x hx hr
  let A := fields (v + Stride.floor4 u)
  let B := fields (Stride.floor4 v + u)
  have ht : |2*signedSum k.1 A - signedSum k.1 B - signedSum k.1 (mirror B)| ≤ 1890/32 :=
    error k.1 v u
  have hp := hs x hx hr
  change Address.large k R ct d A x at hp
  change Address.large k R ct e B x ∨ Address.large k R ct e (mirror B) x
  by_contra hn
  simp only [Address.large,Address.cutoff,not_or,not_le,abs_lt] at hn
  rw [Address.large,Address.cutoff] at hp
  rw [abs_le] at ht
  unfold compatible at h
  rcases le_abs.mp hp with he|he <;> linarith only [ht,hn,h,he]
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
