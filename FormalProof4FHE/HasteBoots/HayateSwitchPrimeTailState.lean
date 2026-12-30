module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeTail

@[expose] public section
/-! Live slots, zip order and memory at the two short-width
loops. The remaining lengths come from the actual slice descriptors. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Tail

abbrev body := Code.fourBreadth
def vm := breadthVM body
abbrev slot := body.locals.length
abbrev Step := Path vm body

def offset (last : Bool) := if last then 60 else 0
def pc (last : Bool) (lo hi : ℕ) := if last then hi else lo

variable (q : Pass) (last : Bool) (i : ℕ)
def fixed : Live Data :=
  [(2,token),(3,span q.b q.n),(4,unit),(6,table q.count q.w),(18,.word q.start)]

def mem (a : Row) := wideBuffer q.cap a
def buffer := mem q (q.upto (at8 q i))
def ptr := pointer slot 8 (at8 q i)
def factors := Cell.vector (stride last) fun j => Scalar.item (q.w (atW q last i+j))
def item := Cell.pair (ptr q i) (factors q last i)
def it : V := .iter (q.n/8) (item q last) i

def start (a : Row) (n : ℕ) : Frame := ⟨n,(slot,mem q a)::fixed q,()⟩
def loop (a : Row) (n : ℕ) (more : Live Data) : Frame :=
  ⟨n,more ++ [(123+offset last,it q last i),(slot,mem q a)] ++ fixed q,()⟩

def head := loop q last i (q.upto (at8 q i)) (pc last 42 90) []
def doneAt := start q q.y (pc last 51 101)
def round (lo hi : ℕ) (more : Live Data) :=
  loop q last (i+1) (q.upto (at8 q i)) (pc last lo hi) more

def selected := round q last i 52 102 [(124+offset last,.present (item q last i))]
def load := round q last i 58 106
  [(128+offset last,ptr q i),(130+offset last,packed (w q last i))]
def pair := round q last i 64 110
  [(128+offset last,ptr q i),(130+offset last,packed (w q last i)),
   (136+offset last,token),(137+offset last,octet q.x (at8 q i))]

def split := round q last i 70 114
  [(128+offset last,ptr q i),(130+offset last,packed (w q last i)),
   (135+offset last,two (packed (x q last i)) (packed (y q last i)))]

def multiplied := round q last i 76 118
  [(128+offset last,ptr q i),(133+offset last,packed (x q last i)),
   (139+offset last,packed (prod q last i))]
def added := round q last i 82 122
  [(128+offset last,ptr q i),(133+offset last,packed (x q last i)),
   (139+offset last,packed (prod q last i)),(147+offset last,packed (plus q last i))]
def combined := round q last i 87 126
  [(128+offset last,ptr q i),(147+offset last,packed (plus q last i)),
   (152+offset last,packed (minus q last i))]
def issue := round q last i 92 128
  [(128+offset last,ptr q i),(160+offset last,output q last i)]
def write := round q last i 98 130
  [(128+offset last,ptr q i),(159+offset last,octet q.y (at8 q i))]

theorem bounds (h : Valid q last) (hi : i < q.n/8) :
    at8 q i % 8 = 0 ∧ at8 q i+8 ≤ q.cap := by
  have := h.aligned
  have := h.end_le
  unfold at8
  omega

theorem load8 (h : Valid q last) (hi : i < q.n/8) :
    (buffer q i).select [at8 q i/8] = octet q.x (at8 q i) := by
  obtain ⟨a,b⟩ := bounds q last i h hi
  rw [buffer,mem,read8 a b,octet,octet]
  congr 2 <;> apply chunk_eq <;> intros <;> exact q.upto_read (by omega)

theorem save8 (h : Valid q last) (hi : i < q.n/8) :
    (buffer q i).replace [at8 q i/8] (octet q.y (at8 q i)) = buffer q (i+1) := by
  obtain ⟨a,b⟩ := bounds q last i h hi
  have e : at8 q (i+1) = at8 q i+8 := by unfold at8; omega
  have u : octet (q.upto (at8 q i+8)) (at8 q i) = octet q.y (at8 q i) := by
    have le : q.b ≤ at8 q i := by unfold at8; omega
    unfold octet
    congr 2 <;> apply chunk_eq <;> intros <;> exact q.upto_write (by omega) (by omega)
  rw [buffer,buffer,e,mem,mem,← u,store8 a b (q.upto_step _ _)]

end Tail

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
