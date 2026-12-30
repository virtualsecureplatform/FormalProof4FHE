module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeTailLoop

@[expose] public section
/-! Derive both short-stage iterators, including their exact
minimum length and the double index at the final stage. -/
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
variable (q : Pass) (last : Bool) (u : ℕ)

def nextIndex := if last then u*2%2^64 else u

def initial : Frame :=
  ⟨pc last 15 51,[(slot,mem q q.x),(2,token),(3,span q.b q.n),(4,unit),
    (6,table q.count q.w),(18,.word u)],()⟩

def indexed : Frame :=
  ⟨pc last 19 56,(109+offset last,.vector (q.count-q.start)
    (fun i => Scalar.item (q.w (q.start+i))))::(slot,mem q q.x)::fixed q,()⟩

theorem index (h : Valid q last) (e : nextIndex last u = q.start) :
    Step (initial q last u) 1 (indexed q last) := by
  intro b
  let m := (initial q last u).before vm body b 0
  have k : vm.run body ((initial q last u).start b) 1 =
      Code.resume (109+offset last) (pc last 19 56)
        ((if nextIndex last u ≤ q.count then some (.vector (q.count-nextIndex last u)
          (fun i => Scalar.item (q.w (nextIndex last u+i)))) else none).map (·,m)) := by
    cases last <;> rfl
  have bound := h.twiddles
  rw [k,e,ite_eq_left (by omega)]
  cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg Cell.word e,trivial⟩

def zipped :=
  pairUp (q.n/4/2) ((q.count-q.start)/stride last)
    (fun i => ptr q i)
    (fun i => .vector (stride last) (fun j => Scalar.item (q.w (q.start+(stride last*i+j)))))

theorem zipped_eq (h : Valid q last) : zipped q last = it q last 0 := by
  have s := h.twiddles
  have e := enough q last h
  have bound : q.n/4/2 ≤ (q.count-q.start)/stride last := by
    cases last <;> norm_num [stride] at e ⊢ <;> omega
  rw [zipped,pairUp,min_eq_left bound,show q.n/4/2 = q.n/8 by omega,it]
  congr 1
  funext i
  unfold item factors atW
  simp only [Nat.add_assoc]

theorem prepare (h : Valid q last) : Step (indexed q last) 6 (head q last 0) := by
  intro b
  have a : q.x = q.upto (at8 q 0) := q.upto_begin.symm
  cases last <;> exact ⟨rfl,rfl,zipped_eq q _ h,congrArg (mem q) a,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem run (h : Valid q last) (e : nextIndex last u = q.start) :
    Step (initial q last u) (1+6+(q.n/8*11+2)) (doneAt q last) :=
  ((index q last u h e).trans (prepare q last h)).trans (complete q last h)

end Tail

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
