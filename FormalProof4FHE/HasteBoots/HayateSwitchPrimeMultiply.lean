module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeProduct

@[expose] public section
/-! Finish the extracted AVX2 multiplication. The visible result
is exactly the canonical scalar product for each of the four lanes. -/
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

def returns (w v : V) (_ : Unit) := v = w

theorem evaluate {m : VM} {p : Body} {xs : List V} {v : V} {i k : ℕ} {e : Frame}
    (a : e.has (Code.invoke m p i xs ())) (t : Total m p e k (returns v)) :
    Code.evaluate m p (i+k) xs = some v := by
  obtain ⟨w,s,h,rfl⟩ := t.use a
  rw [Code.evaluate,Code.eval,Code.invoke_add,h]
  rfl

namespace Reduce

def added (z : Big) : Frame :=
  ⟨54,[(2,token),(5,reg modulus),(68,reg (second z)),(74,reg (partialSum z))],()⟩

def masked (z : Big) : Frame :=
  ⟨66,[(2,token),(5,reg modulus),(74,reg (partialSum z)),(92,flags (keep z))],()⟩

theorem combine (z : Big) : PathTo (lowPart z) 6 (added z) := by
  intro b
  have h : (fun i => sub64 (shl32 (mid z i)) (mid z i)) = second z :=
    funext fun i => middle_term (z i)
  refine ⟨rfl,rfl,rfl,rfl,congrArg reg h,?_,trivial⟩
  exact congrArg (fun q : Quad => reg (fun i => add64 (first z i) (q i))) h

theorem comparison_step (z : Big) : PathTo (added z) 6 (masked z) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem exit (z : Big) : Done (masked z) 5 (returns (reg (final z))) :=
  Total.returned (v := reg (choose (keep z) (partialSum z)
    (fun i => sub64 (partialSum z i) goldilocksModulus))) (s := ())
    (fun _ => rfl) (congrArg reg (last z))

theorem complete (z : Big) : Done (halves z) 35 (returns (reg (final z))) :=
  (exit z).after (((((split_mid z).trans (split_high z)).trans (correction z)).trans
    (combine z)).trans (comparison_step z)) (by decide)

end Reduce

def times (x y : Pack) := Code.evaluate source Code.solinasTimes 38 (Reduce.args x y)

theorem times_return (x y : Pack) : times x y = some (reg (bits (mul x y))) := by
  rw [times,source_eq]
  exact evaluate (Reduce.enter x y) (Reduce.complete _)

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
