module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOracleInput

@[expose] public section
/-! A symbolic word retains its input provenance across a mix.
The symbolic state records completed blocks. Reading the output
queries the supplied ideal byte oracle on the unpadded input.
This interpretation makes no random-permutation assumption and
says nothing about pseudorandomness of a concrete permutation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Symbolic

inductive Term where
  | initial
  | word (bs : Chunk)
  | mixed (left right : Term)
  | state (prior page : Bytes) (w : Fin 25)

def mixTerm : Term → Term → Term
  | .initial,b => b
  | a,b => .mixed a b

def operand : Term → Chunk
  | .word bs | .mixed _ (.word bs) => bs
  | _ => fun _ => 0

theorem operand_mix (a : Term) (bs : Chunk) : operand (mixTerm a (.word bs)) = bs := by
  cases a <;> rfl

def history : Term → Bytes
  | .state prev xs _ => prev ++ xs
  | _ => []

def previous (s : Lane Term) := history (s 24)

def page (s : Lane Term) : Bytes :=
  assemble (fun j => operand (s ⟨j.val,by omega⟩))

def serialize (H : Hash) : Term → Chunk
  | .state prev xs w => extractWord (H (prev ++ strip xs)) w
  | t => operand t

def ideal (H : Hash) : Kernel Term where
  zero := .initial
  load := .word
  store := serialize H
  mix := mixTerm
  permute := fun s => Term.state (previous s) (page s)

theorem zero (H : Hash) : (ideal H).ZeroMix := fun _ => rfl

theorem absorb (H : Hash) (s : Lane Term) (xs : Bytes) (n : xs.length = 136) :
    (ideal H).absorb s xs = Term.state (previous s) xs := by
  let t : Lane Term := fun w => if w.val < 17 then
    mixTerm (s w) (.word (pageWord xs w.val)) else s w
  have kept : previous t = previous s := rfl
  have got : page t = xs := by
    refine Eq.trans ?_ (assemble_eq xs n)
    apply congrArg assemble
    funext j
    dsimp only [t]
    rw [ite_eq_left j.isLt,operand_mix]
  change Term.state (previous t) (page t) = _
  rw [kept,got]

theorem read (H : Hash) (before xs : Bytes) :
    (ideal H).digest (Term.state before (pad xs)) = H (before ++ xs) := by
  funext i
  change extractWord (H (before ++ strip (pad xs))) _ _ = _
  rw [strip_pad,extract_eq]

end Symbolic

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
