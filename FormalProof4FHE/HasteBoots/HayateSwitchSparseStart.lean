module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordColumn
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseLength

@[expose] public section
/-! Connect the leaf invocation and the auxiliary path projection to
the first level. The caller supplies exactly one digest per position
and the leaf messages precede all internal messages. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


def Request.log (a : Request) := leafInputs (unpack a.width a.ids (a.xs.map Serialize.word)) a.ids

def Request.initial (a : Request) (api : Backend) : Buffer :=
  ⟨a.ids.length,fun i => .word (a.ids[i]?.getD 0),api.groups a.log,a.aux⟩

def LeafResult (fn : Hashing) (api : Backend) (a : Request) :=
  fn.leaves a.ids a.xs a.width = some (api.groups a.log,a.log)

variable {a : Request} {fn : Hashing} {api : Backend}

theorem initial_valid (ok : Shape a) (api : Backend) :
    Valid (a.initial api) (a.ids.zip (api.groups a.log)) := by
  have len : (api.groups a.log).length = a.ids.length := by
    simp [Backend.groups_eq,Request.log,leafInputs]
  refine ⟨ok.fits,?_,(List.map_snd_zip len.le).symm,?_,?_⟩
  · simp [Request.initial,List.length_zip,len]
  · intro i hi
    have lt : i < a.ids.length := by simpa [List.length_zip,len] using hi
    simp [Request.initial,List.getElem?_eq_getElem lt]
  · intro x hx
    have mem := List.mem_map_of_mem (f := Prod.fst) hx
    rw [List.map_fst_zip len.ge] at mem
    exact ok.small _ mem

def started (a : Request) (api : Backend) : Frame :=
  {a.pre 40 [(39,positions a.ids),(41,.custom (.hashes (api.groups a.log)))] with state := a.log}

theorem init_path (leaves : LeafResult fn api a) :
    Path fn (a.pre 33) 10 ((a.initial api).outer a.root 0 a.d a.log) := by
  have first : Path fn (a.pre 33) 3 (started a api) := by
    intro b
    let m := (a.pre 33).before (vm fn) Code.sparse b 2
    change Code.Entry.has _ (Code.resume 41 40
      ((fn.leaves (indices a.ids.length fun i => .word (a.ids[i]?.getD 0)) a.xs a.width).map
        (emit m)))
    rw [indices_eq,leaves]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact first.trans (k := 7) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem from_leaves (ok : Shape a) (groups : grouped fn api) (leaves : LeafResult fn api a) :
    Total fn (a.pre 33) (10 + cost a.ids.length a.d)
      (outcome (api.check (unpack a.width a.ids (a.xs.map Serialize.word)) a.root a.d a.ids a.aux)) := by
  have eq := levels groups a.root a.ids.length a.d 0 a.log (a.initial api)
    _ (initial_valid ok api) le_rfl
  have guard : a.d ≤ 32 ∧ a.ids ≠ [] ∧ a.ids.Pairwise (· < ·) ∧
      (∀ i ∈ a.ids, i < 2^a.d) ∧ 0 < a.width :=
    ⟨ok.depth,ok.nonempty,ok.sorted,ok.below,ok.pos⟩
  have spec : api.check (unpack a.width a.ids (a.xs.map Serialize.word)) a.root a.d a.ids a.aux =
      (api.run a.root a.d 0 (a.ids.zip (api.groups a.log)) a.aux).map (a.log ++ ·) := by
    simp only [Backend.check,_root_.guard,ite_eq_left guard,Option.pure_def,
      Option.bind_eq_bind,Option.bind_some,Request.log]
    cases api.run a.root a.d 0 (a.ids.zip (api.groups
      (leafInputs (unpack a.width a.ids (a.xs.map Serialize.word)) a.ids))) a.aux <;> rfl
  rw [spec]
  exact eq.after (init_path leaves) le_rfl

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
