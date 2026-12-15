module
public import FormalProof4FHE.HasteBoots.WhirPbsWitness

@[expose] public section
/-! Honest assignment for the entire PBS patch, including mixed literal
and hidden sources. The witness follows the same schedule as compilation. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsHonest
open NativeFields (goldilocksModulus)
open NativeBlindRotation (Controls step run)
open WhirGateLayout (Circuit)
open WhirGateCubic (Correct)
open WhirOtp (Memory)
open WhirAuxBuilder (Cell)
open WhirPbsEmit (Wire Present)
open WhirPbsRows (State Acc Reads)
open WhirPbsRotation (initial read_initial read_bias)
open WhirPbsRelation (Claim schedule schedule_run result)
open WhirPbsWord (satisfied same combine memory correct)
open WhirPbsWitness (state reads inputs delta diff sides finalWires)
open WhirPbsCompiler (Layout rounds compile)
noncomputable section

structure Wiring (m n : ℕ) where
  skipZero : Bool
  digits : ℕ → Bool → Fin n → Wire m
  pads : ℕ → Bool → Fin n → Cell
  finalDigits : Fin n → Wire m

variable {r m k n l : ℕ} {c : Circuit r m k} {a g : Memory}

/-- Each entry gives the rotation difference and post-step accumulator. -/
def trace (bits : ℕ) : Controls goldilocksModulus n l → Acc n → ℕ → Acc n × Acc n
  | [], x, _ => (0,x)
  | (key,e)::_, x, 0 => (delta e x,step bits key e x)
  | (key,e)::rest, x, j+1 => trace bits rest (step bits key e x) j

def layout (w : Wiring m n) (a : Memory) (bits : ℕ)
    (keys : Controls goldilocksModulus n l) (x : Acc n) : Layout m n where
  skipZero := w.skipZero
  digits i := inputs a (trace bits keys x i).1 (w.digits i)
  state i := state a (trace bits keys x i).2 (w.pads i)
  finalDigits := finalWires a (NativePBS.bias (run bits keys x)) w.finalDigits

theorem path (ok : Correct c a g) (w : Wiring m n) (b : Layout m n) (bits : ℕ)
    (keys : Controls goldilocksModulus n l) (j : ℕ) (x : Acc n) (u : State m n)
    (read : Reads a g u x)
    (digits : ∀ i, b.digits (j+i) = inputs a (trace bits keys x i).1 (w.digits (j+i)))
    (states : ∀ i, b.state (j+i) = state a (trace bits keys x i).2 (w.pads (j+i)))
    (present : Present c (rounds b bits keys j u).1) :
    WhirPbsWord.Zero a g (rounds b bits keys j u).1 ∧
      Reads a g (rounds b bits keys j u).2 (run bits keys x) := by
  induction keys generalizing j x u with
  | nil => exact ⟨fun _ h => False.elim (List.not_mem_nil h),read⟩
  | cons head rest ih =>
    obtain ⟨key,e⟩ := head
    have ds : b.digits j = inputs a (delta e x) (w.digits j) := digits 0
    have st : b.state j = state a (step bits key e x) (w.pads j) := states 0
    rw [rounds] at present ⊢
    obtain ⟨first,more⟩ := WhirPbsEmit.split present
    have tail := (WhirPbsEmit.split more).2
    have nextRead : Reads a g (b.state j) (step bits key e x) := by rw [st]; exact reads _ _
    have recRows := ih (j+1) _ _ nextRead (fun i => by
      rw [show j+1+i = j+(i+1) by omega,digits,trace]) (fun i => by
      rw [show j+1+i = j+(i+1) by omega,states,trace]) tail
    refine ⟨combine ?_ (combine ?_ recRows.1),recRows.2⟩
    · rw [ds] at first ⊢
      exact sides fun h i => satisfied ok (w.digits j h i) (diff read e h i)
        (WhirPbsCompiler.each first h i)
    · rw [ds]
      exact sides fun h i => same ((nextRead h i).trans
        (WhirPbsWitness.next read bits e key (w.digits j) h i).symm)

def honest (x : Claim) (a : Memory) (w : Wiring m x.n) : Layout m x.n :=
  let _ := x.nz
  let front := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  layout w a x.brBits (schedule w.skipZero (NativePBS.controls x.key front)) (NativePBS.initial front)

theorem solved (x : Claim) (w : Wiring m x.n) (right : x.output = result x)
    (ok : Correct c a g) (installed : Present c (compile x (honest x a w))) :
    WhirPbsWord.Zero a g (compile x (honest x a w)) := by
  let _ := x.nz
  let front := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  let keys := schedule w.skipZero (NativePBS.controls x.key front)
  let start := NativePBS.initial front
  let b := honest x a w
  obtain ⟨br,ks⟩ := WhirPbsEmit.split installed
  have h := path ok w b x.brBits keys 0 start (initial start) (read_initial _)
    (fun i => by rw [Nat.zero_add]; rfl) (fun i => by rw [Nat.zero_add]; rfl) br
  refine combine h.1 ?_
  have eq : x.output = NativeKeySwitch.extract x.shape
      (CanonicalKeySwitch.switch x.ksBits x.key.switching (NativePBS.bias (run x.brBits keys start))) := by
    unfold keys
    rw [schedule_run]
    exact right
  rw [eq] at ks ⊢
  exact WhirPbsWitness.last ok (read_bias h.2) _ _ _ w.finalDigits ks

theorem witness (x : Claim) (w : Wiring m x.n) (right : x.output = result x)
    (installed : Present c (compile x (honest x a w))) :
    ∃ g, Correct c a g ∧ WhirPbsWord.Zero a g (compile x (honest x a w)) :=
  ⟨memory c a,correct c a,solved x w right (correct c a) installed⟩

end
end FormalProof4FHE.HasteBoots.WhirPbsHonest
