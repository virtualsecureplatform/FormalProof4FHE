module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishReturn

@[expose] public section
/-! The returned vector is exactly the denotation of the consumed residual. -/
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

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
variable {p : Plan K}

def work (r : Residual Goldilocks p) (own : Bool) : Work :=
  ⟨p.k,p.m,Expansion.extend r.explicit,r.scale,own,r.terms,r.powers⟩

def unpack : V → K
  | .custom (.ext x) => x
  | _ => 0

def decode (k : ℕ) : V → Option (Fin k → K)
  | .vector n f => if n = k then some (fun i => unpack (f i)) else none
  | _ => none

def execute (r : Residual Goldilocks p) (own : Bool) : Option p.Message := do
  let v ← (work r own).execute
  decode p.k v

theorem execute_eq (r : Residual Goldilocks p) (own : Bool) (pow : p.k = 2^p.m)
    (bits : p.m < 64) : execute r own = some r.finish := by
  let w := work r own
  have fits : w.Fits := ⟨pow,bits⟩
  rw [execute,Work.execute_eq _ fits]
  change decode p.k (arr p.k (w.total w.cs.length)) = _
  rw [arr,decode,ite_eq_left rfl]
  congr 1
  funext i
  rw [vals,ite_eq_left i.isLt,ext,unpack,w.total_eq]
  change r.scale*Expansion.extend r.explicit i + sumTerms r.terms i + geo r.powers i = _
  rw [Expansion.extend,dite_eq_left i.isLt]
  rfl

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
