module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideRun
public import FormalProof4FHE.HasteBoots.HayateGoldScalar

@[expose] public section
/-! Normalize the actual accumulator calls before checking the long
unrolled products. The adapter reads both returned limbs and
rebuilds their tuple at each Rust call boundary. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

def gold (n : ℕ) : V := .data 0 fun j => if j = 0 then .word n else .empty
def tuple (z : Acc) : V := .pair (.wide z.1) (.word z.2)

def dispatch (create : ℕ → ℕ) (p : Acc → ℕ → Option Acc) (s : Acc → Option Acc)
    (m : Acc → Acc → Option Acc) (r : Acc → Option V)
    (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 318,[.word x] => some (gold (create x))
  | 425,[.wide x,.word y,.wide t] => (p (x,y) t).map tuple
  | 426,[.wide x,.word y] => (s (x,y)).map tuple
  | 427,[.wide x,.word y] => r (x,y)
  | 490,[.wide x,.word y,.wide z,.word t] => (m (x,y) (z,t)).map tuple
  | _,_ => none

def calls := dispatch Words.make
  (fun x t => (ops 425 (words x ++ [.wide t])).bind unpack)
  (fun x => (ops 426 (words x)).bind unpack)
  (fun x y => (ops 490 (words x ++ words y)).bind unpack)
  (fun x => ops 427 (words x))

def fast := dispatch (fun x => x)
  (fun x t => some (plus x t))
  (fun x => some (seven x))
  (fun x y => some (merge x y))
  (fun x => some (.word (finish x).val))

theorem calls_eq : calls = fast := by
  unfold calls fast
  rw [show Words.make = (fun x => x) from funext Words.make_eq,
    show (fun x t => (ops 425 (words x ++ [.wide t])).bind unpack) = _ from
      funext (fun x => funext (plus_run x)),
    show (fun x => (ops 426 (words x)).bind unpack) = _ from funext scale_run,
    show (fun x y => (ops 490 (words x ++ words y)).bind unpack) = _ from
      funext (fun x => funext (merge_run x)),funext finish_run]

def row (a : Sextic) : V :=
  .vector 6 fun i => if h : i < 6 then gold (a ⟨i,h⟩).val else .empty

def field (c : V) (k : Fin 6) := (c.part k.val).field 0

def unpackRow (c : V) : Sextic := fun k =>
  match field c k with
  | .word n => trunc n
  | _ => 0

theorem unpack_eq (c : V) (a : Sextic) (h : ∀ k, field c k = .word (a k).val) :
    unpackRow c = a := by
  funext k
  rw [unpackRow,h]
  exact Fin.ext (Nat.mod_eq_of_lt (a k).isLt)

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
