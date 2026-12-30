module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightFill

@[expose] public section
/-! Both map_init entry points return the eight digests and their exact ordered hash inputs. -/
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

namespace Weight
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open NativeTranscript (utf8)
open NativeRootMessage (payload)
open WhirMultiProof (Raw raw)

namespace Batch
variable (H : Hash) (g : ℕ) (xs : Values) (old : Buffers) (j : ℕ)

def messages := List.ofFn (keys g xs)
def answer := ((.custom (.digests ((messages g xs).map H)) : V),messages g xs)

theorem complete :
    Code.Total (vm H encoded) Code.weightBatch (filling g xs old 8) 6
      (fun v s => (v,s) = answer H g xs) := by
  let e := filling g xs old 8 13 [(16,.absent)]
  have stop : Path H (filling g xs old 8) 1 e := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have last : Code.Total (vm H encoded) Code.weightBatch e 5
      (fun v s => (v,s) = answer H g xs) := by
    dsimp only [e,filling]
    rw [current_end,vm_eq]
    exact Code.Total.returned (v := (answer H g xs).1) (s := (answer H g xs).2)
      (fun _ => rfl) rfl
  exact last.after stop le_rfl

def execute (cap : V) :=
  Code.eval (vm H encode) Code.weightBatch (6+4*8+6)
    (Code.external Code.weightBatch [cap,arg g xs] (buffers old)) []

theorem execute_eq (cap : V) (full : xs.length = 2048) :
    execute H g xs old cap = some (answer H g xs) := by
  have run := (complete H g xs old).after
    ((start_fill H g xs old full).trans (steps H g xs old 8 le_rfl)) le_rfl
  let vs := Code.external Code.weightBatch [cap,arg g xs] (buffers old)
  have init : (start g xs old).has (.atBlock 0 (Code.args vs [])) := ⟨rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨v,s,done,eq⟩ := run.use init
  rw [execute,encode_spec,← eq]
  exact Code.eval_iff.mpr done

abbrev Runner := ℕ → Values → Buffers → V → Option (V × Log)

/-- Use exactly the eight-way backend installed by the caller. -/
def via (api : Backend) : Runner := fun n ys buf cap =>
  let u := vmWith (fun b => Shake.execute (Shake.ofBackend api) (List.ofFn b)) encode
  Code.eval u Code.weightBatch (6+4*8+6)
    (Code.external Code.weightBatch [cap,arg n ys] (buffers buf)) []

theorem via_eq (api : Backend) : via api = execute api.hash := by
  have eq : (fun buf : Buffers => Shake.execute (Shake.ofBackend api) (List.ofFn buf)) =
      fun buf => some ((List.ofFn buf).map api.hash,List.ofFn buf) := by
    funext buf
    rw [Shake.execute_eq,ite_eq_left List.length_ofFn]
    rfl
  funext n ys buf cap
  rw [via,execute,vm_eq,eq]

def captured (buf : V) : V := .pair buf (.pair (.word g) (elems xs))

attribute [local irreducible] execute

def wrapper (run : Runner) : Machine Data Log :=
  ⟨globals,fun id vs m =>
    match id,vs with
    | 49,[cap,v] => do
      let .custom (.buffers buf) := v.field 0 | none
      let .word g := (v.field 1).field 0 | none
      let .custom (.elements xs) := (v.field 1).field 1 | none
      let (r,s) ← run g xs buf cap
      pure (r,{m with state := m.state ++ s})
    | _,_ => none⟩

def runMut (run : Runner) (n : ℕ) (ys : Values) (buf : Buffers) (cap : V) :=
  Code.eval (wrapper run) Code.weightBatchMut 2
    [cap,captured n ys (buffers buf)] []

def invoke := runMut (execute H) g xs old

theorem invoke_eq (capture : ℕ → V) (full : xs.length = 2048) :
    invoke H g xs old (.data 0 capture) = some (answer H g xs) := by
  let cap : V := .data 0 capture
  let vs := [cap,captured g xs (buffers old)]
  let m := Code.before (wrapper (execute H)) Code.weightBatchMut 0 vs []
  have step : Code.invoke (wrapper (execute H)) Code.weightBatchMut 1 vs [] =
      Code.resume 0 2 ((execute H g xs old cap).bind fun z =>
        some (z.1,{m with state := [] ++ z.2})) := rfl
  rw [invoke,runMut,Code.eval,Code.invoke_add _ _ 1 1,step,execute_eq _ _ _ _ _ full]
  rfl

end Batch

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
