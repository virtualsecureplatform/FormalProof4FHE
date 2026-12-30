module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedSum
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedInvariant
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeVectorTile

@[expose] public section
/-! Call boundary for reducing a tile. Check every lane of the
caller-supplied constants before specializing the callee proofs.
The service implements the range iterator and the broadcast used
to multiply wrapped terms by seven. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 480000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

namespace Output

structure Ops where
  new : ℕ → ℕ
  reduce : Reg → Reg → Reg → Option V
  mul : Reg → Reg → Option V
  add : Reg → Reg → Option V
  canonize : Reg → Option V
  sum : Reg → Option U

def actual : Ops :=
  ⟨Words.make,fun a b c => evaluate 504 [.custom a,.custom b,.custom c,E,P],
    fun a b => evaluate 506 [.custom a,.custom b,E,B],
    fun a b => basic 507 [.custom a,.custom b,E],
    fun a => basic 508 [.custom a,P,E],hsum⟩

def fast : Ops :=
  ⟨fun x => x,fun a b c => some (.custom (reduced (a,b,c))),
    fun a b => some (.custom (zip times a b)),
    fun a b => some (.custom (zip addition a b)),
    fun a => some (.custom (canon ∘ a)),fun a => some (horizontal a)⟩

attribute [local irreducible] basic evaluate hsum reduced zip times canon horizontal

theorem actual_eq : actual = fast := by
  unfold actual fast
  rw [show Words.make = (fun x => x) from funext Words.make_eq]
  congr 1
  · exact funext fun a => funext fun b => funext (reduce_run a b)
  · exact funext fun a => funext (multiply_run a)
  · exact funext fun a => funext (addition_run a)
  · exact funext canon_run
  · exact funext hsum_run

def same (v : Reg) (x : U) := decide (∀ i, v i = x)

theorem same_iff {v : Reg} {x : U} : same v x = true ↔ v = dup x := by
  rw [same,decide_eq_true_eq]
  exact ⟨fun h => funext h,fun h i => congrFun h i⟩

def dispatch (op : Ops) (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 504,[.custom a,.custom b,.custom c,.custom e,.custom p] =>
    if same e eps && same p modulus then op.reduce a b c else none
  | 505,[.custom a] => (op.sum a).map single
  | 506,[.custom a,.custom b,.custom e,.custom t] =>
    if same e eps && same t Simd.base then op.mul a b else none
  | 507,[.custom a,.custom b,.custom e] =>
    if same e eps then op.add a b else none
  | 508,[.custom a,.custom p,.custom e] =>
    if same p modulus && same e eps then op.canonize a else none
  | 438,[.word n] => some (.custom (dup (word n)))
  | 318,[.word n] => some (single (word (op.new n)))
  | _,_ => none

def calls (op : Ops) (id : ℕ) (xs : List V) (m : Locals Reg Unit) : Reply Reg Unit :=
  match id,xs with
  | 78,[.data 0 r] =>
    match r 0,r 1 with
    | .word a,.word b => some (.iter (b-a) (fun i => .word (a+i)) 0,m)
    | _,_ => none
  | 79,[.ptr p] => moveNext m p
  | _,_ => (dispatch op id xs).map (·,m)

def engine (op : Ops) : Machine Reg Unit := ⟨Code.sexticGlobal,calls op⟩

abbrev vm := engine fast
abbrev body := Code.avxFinish

def args (s : Buffer) : List V := [pack s,E,B,P]

end Output

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
