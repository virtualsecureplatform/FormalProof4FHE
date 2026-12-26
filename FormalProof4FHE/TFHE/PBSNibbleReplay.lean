module
public import FormalProof4FHE.TFHE.PBSNibbleAction
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Nibble
open Triple.Dormant
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)

abbrev Cells := ℕ → Option (Fin 2048)
abbrev Sites := Stage → Option ℕ
abbrev HistoryLog := ℕ → Cipher

structure Book where
  regs : Registers
  log : HistoryLog

def fix (a : Option (Fin 2048)) (z : Frame) : Frame := (a.getD z.1,z.2)

def write (j : ℕ) (o : Op) (a : Option (Fin 2048)) (z : Book) (W : SwitchMasks) : Book :=
  let c := Hybrid.query z.regs o
  let y := fix a (Merge.frame t (attach k W) c)
  ⟨Hybrid.next t k z.regs y,Function.update z.log j c⟩

/-- For counting, pin a selection of starting cells to specified values.
All entries of the switch table and the entire ring tape are shared. -/
def replay (C : Cells) : List Op → SwitchMasks → Book
  | [], _ => ⟨f,0⟩
  | o::os,V => write t k os.length o (C os.length) (replay C os V) V

theorem real : (replay t k f (fun _ => none) os W).regs = Hybrid.run t k f os W := by
  induction os with
  | nil => rfl
  | cons a l ih =>
    rw [Hybrid.run_cons,replay,write]
    simp only [ih]
    rfl

def respects (C : Cells) (J : Sites) :=
  ∀ i j, J i = some j → (C j).isSome

def disjoint (J : Sites) := ∀ i j l, J i = some l → J j = some l → i = j

def entries (J : Sites) (D : Directions) (L : HistoryLog) (n : ℕ) :=
  ∀ i j, j < n → coeff (L j) (D i) = if J i = some j then 1 else 0

def eligible (J : Sites) (D : Directions) (b : Book) (n : ℕ) (o : Op) :=
  disjoint J ∧ (∀ i j, J i = some j → j < n) ∧ entries J D b.log n ∧
    ∀ i, scaled i (coeff (Hybrid.query b.regs o) (D i))

def exposed (J : Sites) (b : Book) (n : ℕ) (o : Op) :=
  ∃ D, eligible J D b n o

def old (J : Sites) (L : HistoryLog) (W : SwitchMasks) : Draw := fun i =>
  match J i with
  | none => 0
  | some j => bits (seen k (L j) W)

def displacement (J : Sites) (L : HistoryLog) (W : SwitchMasks) (u : Draw) : Steps :=
  fun i => offset (old k J L W i) (u i)
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
