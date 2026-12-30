module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOutBytes

@[expose] public section
/-! Normal return of the shared output method. The result agrees
byte for byte with the first 64 output bytes in each of the eight
lanes, for every state and every interpretation of the word store. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 110000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Squeeze

variable (k : Kernel W) (s : State W)

theorem lanes_out {i : ℕ} (hi : i ≤ 8) :
    Path (vm k) p (output k s 0 blank) (i*79) (output k s i (result k s i 0)) := by
  induction i with
  | zero =>
    rw [result_start]
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul,← result_end]
    exact (ih (by omega)).trans (((openRow k s _ hi).trans (row k s hi (le_refl 8))).trans
      (closeRow k s _ _))

def done (g : Grid W) : Frame W := ⟨20,[(36,grid 8 64 g)],()⟩
theorem finish (g : Grid W) :
    Path (vm k) p (output k s 8 g) 2 (done g) := by
  intro b
  refine exhausted 40 41 17 8 rfl ?_
  exact ⟨rfl,rfl,rfl,trivial⟩

def fuel := 2+(8*58+4+8*79+2+1)

def run (v : V W) := Code.evaluate (vm k) p fuel [v]

theorem returned {u : VM W} {body : Body} {e f : Frame W} {a b : ℕ}
    {args : List (V W)} {v : V W} (start : e.has (Code.invoke u body a args ()))
    (loop : Path u body e b f)
    (endAt : ∀ m, u.run body (f.start m) 1 = .returned v ()) :
    Code.evaluate u body (a+(b+1)) args = some v := by
  obtain ⟨m,h⟩ := Entry.restart start
  obtain ⟨t,h'⟩ := Entry.restart (loop m)
  unfold Code.evaluate Code.eval
  rw [Code.invoke_add,h,Machine.run_add,h',endAt]
  rfl

theorem last (g : Grid W) (b : Store W) :
    (vm k).run p ((done g).start b) 1 = .returned (grid 8 64 g) () := rfl

attribute [local irreducible] Machine.run Code.Path Code.evaluate
theorem both :
    Path (vm k) p (inFrame s 0 blank) (8*58+4+8*79+2) (done (result k s 8 0)) := by
  have ready := prepare k s
  unfold words at ready
  exact Code.Path.trans (Code.Path.trans (Code.Path.trans
    (wordLoop k s (le_refl 8)) ready) (lanes_out k s (le_refl 8))) (finish k s _)

theorem run_eq : run k (packed s) = some (grid 8 64 (result k s 8 0)) :=
  returned (enter k s) (both k s) (last k _)

def read (v : V W) : Option (Vector Digest) := do
  let .vector 8 f := v | none
  some (fun i j => byte ((f i.val).part j.val))

def extract (v : V W) := (run k v).bind read

theorem extract_eq : extract k (packed s) = some (k.output s) := by
  rw [extract,run_eq]
  apply congrArg some
  funext i j
  change byte (if j.val < 64 then result k s 8 0 i.val j.val else .empty) = _
  rw [ite_eq_left j.isLt,result,dite_eq_left ⟨i.isLt,j.isLt,Or.inl i.isLt⟩,byte_octet]

end Squeeze

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
