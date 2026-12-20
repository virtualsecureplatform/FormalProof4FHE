module
public import FormalProof4FHE.TFHE.PBSMixedCountScale
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)
open ShuffleSum (fibres disp preimage)

/-- A proposed 64-by-64 table, with 48 bits per entry. All entries
are checked below against the recurrence on natural numbers. -/
def block := 48 * 64
def size := block * 64
def units : ℕ := ((1 <<< size)-1) / ((1 <<< block)-1)

def horiz (m : ℕ) (a : C) :=
  let d := 48 * a.val
  let mask := units * ((1 <<< d)-1)
  ((m <<< d) &&& (((1 <<< size)-1) - mask)) ||| ((m >>> (block-d)) &&& mask)

def vert (m : ℕ) (a : C) :=
  let d := block * a.val
  ((m <<< d) % (1 <<< size)) + (m >>> (size-d))

def advance (m : ℕ) (a : C) :=
  m + horiz m a + horiz m (-a) + vert m a

def run (a : C) (init : ℕ) : ℕ → ℕ
  | 0 => init
  | r+1 => advance (run a init r) a

def strip (m : ℕ) (y : C) := (m >>> (block*y.val)) &&& ((1 <<< block)-1)
def get (m : ℕ) (x y : C) := (strip m y >>> (48*x.val)) &&& ((1 <<< 48)-1)
def agrees (m p : ℕ) (a : C) : Prop :=
  ∀ x y : C, get p x y = get m x (y-a) + get m (x-a) y + get m x y + get m (x+a) y

def balanced (m : ℕ) := run 1 (run (-1) 1 m) m

def value (a : C) (m n : ℕ) :=
  ∑ x : C, ∑ y : C, get (balanced n) x y * get (balanced m) (-(a*x)) (-(a*y))

def large (a : C) := 4 ≤ a.val ∧ a.val ≤ 60 ∧ a.val ≠ 21 ∧ a.val ≠ 43 ∧ (a.val ≤ 30 ∨ 34 ≤ a.val)

def many (a : C) := large a → value a 8 8 ≤ 46356162580665324

def valid (a : C) (p n : ℕ) :=
  ∀ j : Fin n, agrees (run a p j) (run a p (j.val+1)) a
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
