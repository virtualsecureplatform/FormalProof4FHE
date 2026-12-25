module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskTransform
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskMeter
open InputIndexedOracle (World)
open WhirMultiProof (Raw plain array raw raw_len array_len)
open WhirOpeningRows (lanes Flat)
open NativeRootMessage (Digest)
open WhirNativeFractionRootMeter (meter levels hash_meter)
open WhirHonestRootProgram (program computed)
open WhirHonestAdaptivePlan (value cost)
open WhirOtp (pad Memory)
open WhirMainInner (generator)
open WhirConcreteV13Profile (aux)
noncomputable section

theorem plainWidth (ctx : Digest) (i : ℕ) (v : Fin 4 → Fin 4 → Raw) :
    (plain ctx i v).length = 212 := by
  have len (u : Fin 4 → Raw) : (array raw u).length = 32 := array_len _ raw_len u
  simp only [plain,show (4:ℕ) ≠ 1 by decide,ite_false,List.length_append,
    List.length_ofFn,TranscriptFrame.littleEndian_length,array_len _ len]
  rfl

def tree (ctx : Digest) (v : Flat) := program (fun i => plain ctx i) (lanes v) 15

theorem measure (w : World) (f : ℕ → ℕ) (ctx : Digest) (v : Flat) :
    meter w f (tree ctx v) = 32768 * f 212 + 32767 * f 134 := by
  unfold tree program
  apply levels w f 15 0 _ (f 212)
  intro i
  rw [hash_meter]
  exact congrArg f (plainWidth _ _ _)

def commit (m : Memory) :=
  tree aux (WhirHonestSource.mask (generator 17) (fun k => pad m (4*k)))

variable (w : World) (m : Memory)

private theorem asResult {p : OracleProgram.Program Digest} {d : Digest} {n : ℕ}
    (h : WhirHonestRootProgram.Computes w p d n) : value p w = d ∧ cost p w = n := h

theorem exact_cost :
    value (commit m) w = WhirHonestBase.maskRoot w aux
      (WhirHonestSource.mask (generator 17) (fun k => pad m (4*k))) ∧
    cost (commit m) w = 65535 :=
  asResult w (computed w (fun i => plain aux i)
    (lanes (WhirHonestSource.mask (generator 17) (fun k => pad m (4*k)))) 15)

theorem exact_traffic :
    meter w id (commit m) = 11337594 ∧ meter w (fun _ => 64) (commit m) = 4194240 ∧
    meter w (fun n => 42+n) (commit m) = 14090064 ∧
    meter w (fun n => 1+(42+n)/136) (commit m) = 131070 := by
  unfold commit
  repeat' apply And.intro
  all_goals rw [measure]
  decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskMeter
