module
public import FormalProof4FHE.HasteBoots.HayateInterrupt

@[expose] public section
/-!
# Public table bounds before checking any private tuples

These bounds apply equally to the low-byte, high-byte, nonzero,
and three radix-32 table formats. Only public data is used on the
rejection path, without a candidate witness or multiplicities.
-/
namespace FormalProof4FHE.HasteBoots.HayateTable

open HayateGoldSix (K)
open HayateRadix (outgoing)
open HayateComparison (loTable hiTable guardTable firstTable middleTable lastTable)
open HayateGrand (Job)
open HayateStops (small)
open HayateProfiles (Tape)
open HayateAddress (Leaf)
open HayateOrder (Transcript)
open HayateQuantumFold (scalar)
open HayateInterrupt (interrupted preserves)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def publicRow (xs : List K) :=
  loTable xs ∨ hiTable xs ∨ guardTable xs ∨ firstTable xs ∨
    (∃ l, middleTable l xs) ∨ lastTable xs

theorem nat {i : ℕ} (lt : i < 1025) : small (i : K) := ⟨⟨i,lt⟩,rfl⟩

theorem bit (l x y : ℕ) : small ((outgoing l x y : ℕ) : K) := by
  apply nat
  unfold outgoing
  split <;> decide

theorem entry {xs : List K} (valid : publicRow xs) (v : K) (mem : v ∈ xs) : small v := by
  have zero : small 0 := by simpa using nat (i := 0) (by decide)
  have one : small 1 := by simpa using nat (i := 1) (by decide)
  rcases valid with ⟨x,y,rfl,h⟩|⟨x,rfl,i,rfl⟩|⟨x,rfl,i,rfl⟩|⟨x,rfl⟩|
    ⟨l,x,b,rfl⟩|⟨x,b,_,rfl⟩
  · rcases h with ⟨i,rfl,rfl⟩|⟨rfl,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact nat (by omega)
      exact zero
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> assumption
  · simp only [List.mem_singleton] at mem
    rw [mem]
    exact nat (by omega)
  · simp only [List.mem_singleton] at mem
    rw [mem]
    exact nat (by omega)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact nat (by omega)
    exact bit _ _ _
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact nat (by omega)
    · exact nat (by omega)
    exact bit _ _ _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> exact nat (by omega)

variable {I D : Type} {n : ℕ} {W : QReg → Type} {bs : List Bool}

theorem rows (job : Job I n) (legal : ∀ r, publicRow (List.ofFn (job.table r))) :
    ∀ a b, small (job.table a b) :=
  fun a b => entry (legal a) _ (List.mem_ofFn.mpr ⟨b,rfl⟩)

theorem reciprocal (t : Transcript D W bs) (f : D → Tape) (l : Leaf W)
    (i j : Fin bs.length) (next : i.val = j.val+1) (keep : preserves t i j f l)
    (job : Job I n) (legal : ∀ r, publicRow (List.ofFn (job.table r)))
    (retry : job.retry (scalar (f (t.query j f l)),scalar (f (t.query i f l)))) :
    interrupted t f l :=
  HayateInterrupt.retried t f l i j next keep job.columns (rows job legal) retry

end
end FormalProof4FHE.HasteBoots.HayateTable
