module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionWidths
public import FormalProof4FHE.HasteBoots.WhirHonestFourRoots
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionRootMeter
open InputIndexedOracle (Input World)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open WhirHonestRootProgram (reduce hash up)
open WhirHonestRootSelector.Row (selector merkle finish)
open WhirHonestLayout (standalone)
open WhirGroupSlots (Blocks Row)
noncomputable section

/-- Charge a hash by its payload size. The logical service log counts
each occurrence independently, even when the inputs coincide. -/
def weight (f : ℕ → ℕ) : Observation → ℕ
  | .hash msg _ => f msg.length
  | _ => 0

def meter {α : Type} (w : World) (f : ℕ → ℕ) (p : Program α) :=
  (((OracleProgram.run p (shared w)).run.2).map (weight f)).sum

variable (w : World) (f : ℕ → ℕ)

theorem pure_meter {α : Type} (a : α) : meter w f (.pure a) = 0 := rfl

theorem bind_meter {α β : Type} (p : Program α) (q : α → Program β) :
    meter w f (OracleProgram.bind p q) = meter w f p + meter w f (q (value p w)) := by
  simp only [meter,OracleProgram.run_bind,ObservationReplay.run_bind,
    List.map_append,List.sum_append,value]

theorem hash_meter (x : Input) : meter w f (hash x) = f x.length := by
  change f x.length + 0 = _
  exact Nat.add_zero _

theorem levels (height offset : ℕ) (p : ℕ → Program Digest) (n : ℕ)
    (cost : ∀ i, meter w f (p i) = n) :
    meter w f (reduce height offset p) = 2^height * n + (2^height - 1) * f 134 := by
  induction height generalizing offset p n with
  | zero => simp only [reduce,cost,pow_zero,one_mul,Nat.sub_self,zero_mul,add_zero]
  | succ h ih =>
    have step (i : ℕ) : meter w f (up (offset+1) p i) = n + (n + f 134) := by
      unfold up
      simp only [bind_meter,cost,hash_meter,WhirMultiProof.node_length]
    rw [reduce,ih _ _ _ step,pow_succ]
    have eq : 2^h*2 - 1 = 2^h + (2^h-1) := by
      have : 0 < 2^h := by positivity
      omega
    rw [eq]
    ring

theorem plainWidth (ctx : Digest) (i : ℕ) (v : Fin 1 → Fin 4 → WhirMultiProof.Raw) :
    (WhirMultiProof.plain ctx i v).length = 120 := by
  have len (u : Fin 4 → WhirMultiProof.Raw) :
      (WhirMultiProof.array WhirMultiProof.raw u).length = 32 :=
    WhirMultiProof.array_len _ WhirMultiProof.raw_len u
  simp only [WhirMultiProof.plain,ite_true,WhirMultiProof.header,List.length_append,
    List.length_ofFn,TranscriptFrame.littleEndian_length,WhirMultiProof.array_len _ len]
  rfl

theorem tree (ctx : Digest) (a : Blocks) (r : Row) :
    meter w f (selector standalone ctx a r) = 32768 * f 120 + 32767 * f 134 := by
  unfold selector
  rw [bind_meter]
  have empty (d : Digest) : finish standalone ctx r d = .pure d := by
    exact ite_eq_left (show (standalone.width r).val = 1 ∧ (standalone.slot r).val = 0 from ⟨rfl,rfl⟩)
  rw [empty,pure_meter,add_zero]
  unfold merkle WhirHonestRootProgram.program
  apply levels w f 15 0 _ (f 120)
  intro i
  rw [hash_meter]
  exact congrArg f (plainWidth _ _ _)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionRootMeter
