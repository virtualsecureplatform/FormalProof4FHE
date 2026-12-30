module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsNeg
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDomains
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupNext

@[expose] public section
/-! The two monomorphized WHIR callbacks and the square_n loop. The setup extraction uses trait declaration 46 for Fn. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Domains
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open Material (V Data ok)


/-- Charon resolves the unique shared call in each body to the
implementation checked by the call inventory. -/
def specialize (impl : ℕ) (p : Body) : Body :=
  {p with blocks := p.blocks.map fun b =>
    match b.exit with
    | .call ⟨dst,.trait 46 0 name,args⟩ yes no =>
      {b with exit := .call ⟨dst,.direct impl name,args⟩ yes no}
    | _ => b}

abbrev FieldCall := ℕ → List V → Option V

def fieldCalls (op : Words.FieldOps) (negate : Goldilocks → Goldilocks) : FieldCall
  | 184,[.custom (.base x),.custom (.base y)] => some (Material.base (op.binary .times x y))
  | 186,[] => some (Material.base op.one)
  | 187,[.custom (.base x)] => some (Material.base (negate x))
  | 188,[.custom (.base x),.custom (.base y)] => some (.flag (op.equal x y))
  | _,_ => none

def fieldCall := fieldCalls Words.fieldModel (fun x => -x)
def sourceFields := fieldCalls Words.fieldSource Words.fieldNeg

theorem sourceFields_eq : sourceFields = fieldCall := by
  rw [sourceFields,Words.fieldSource_eq,Words.fieldNeg_eq]
  rfl

def squareCall (f : FieldCall) : ℕ → List V → Option V
  | 169,[cap,v] => Code.evaluate (Code.plain f) Code.squareFn 2 [cap,v]
  | _,_ => none

abbrev squaresVM := Code.plain (squareCall fieldCall)
def squareBody := specialize 169 Code.squareN

def squaring (x : Goldilocks) (n : ℕ) (cap : V) : Material.Frame :=
  ⟨1,[(1,Material.base x),(2,.word n),(3,cap)],()⟩

def squares (x : Goldilocks) (n : ℕ) (cap : V) :=
  Code.evaluate (Code.plain (squareCall sourceFields)) squareBody (1+(3*n+2)) [Material.base x,.word n,cap]

theorem step (x : Goldilocks) (n : ℕ) (cap : V) (fit : n < 2^64) :
    Code.Path squaresVM squareBody (squaring x (n+1) cap) 3 (squaring (x*x) n cap) := by
  intro b
  refine ⟨rfl,rfl,rfl,?_,rfl,trivial⟩
  change Cell.word ((n+1+2^64-1) % 2^64) = (Cell.word n : V)
  rw [show n+1+2^64-1 = n+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt fit]

theorem loop (x : Goldilocks) (n : ℕ) (cap : V) (fit : n ≤ 2^64) :
    ∀ b, squaresVM.run squareBody ((squaring x n cap).start b) (3*n+2) =
      .returned (Material.base (x^(2^n : ℕ))) () := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,pow_one]
    intro b
    rfl
  | succ n ih =>
    intro b
    obtain ⟨c,h⟩ := Code.Entry.restart (step x n cap (by omega) b)
    rw [show 3*(n+1)+2 = 3+(3*n+2) by omega,Machine.run_add,h,ih _ (by omega),
      pow_succ',pow_mul,sq]

theorem squares_eq (x : Goldilocks) (n : ℕ) (cap : V) (fit : n ≤ 2^64) :
    squares x n cap = some (Material.base (x^(2^n : ℕ))) := by
  have first : (squaring x n cap).has
      (Code.invoke squaresVM squareBody 1 [Material.base x,.word n,cap] ()) := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨b,h⟩ := Code.Entry.restart first
  rw [squares,sourceFields_eq,Code.evaluate,Code.eval,Code.invoke_add,h,loop _ _ _ fit]
  rfl

end Domains

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
