module
public import FormalProof4FHE.HasteBoots.HayateSwitchDomainServices

@[expose] public section
/-! Execute the WHIR constructor guards through domain-size arithmetic and the two monomorphized root checks. -/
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
variable (table : Lookup) (verify : Checked) (i : Fin 6)


def args (num rate : ℕ) : List V :=
  [.word num,.word rate,.word 1,.word 5,.word 5,.word 4]

def dimensions : Live Data :=
  [(1,.word (stage i).K.log2),(2,.word (stage i).rate),(3,.word 1),(4,.word 5),
    (5,.word 5),(6,.word 4),(49,.word (bits i))]

def requesting : Material.Frame := ⟨51,(55,.word (bits i))::dimensions i,()⟩

def supplied : Material.Frame :=
  ⟨59,(52,ok (Material.base (candidate i)))::dimensions i,()⟩

def computed : Material.Frame :=
  ⟨62,(65,.present (Material.base (liveRoots i)))::dimensions i,()⟩

theorem before_root :
    (requesting i).has
      (Code.invoke (scheduleVM table verify) Code.whirFirst 21
        (args (stage i).K.log2 (stage i).rate) ()) := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem read_path (h : Cached table) :
    Code.Path (scheduleVM table verify) Code.whirFirst (requesting i) 4 (supplied i) := by
  intro b
  let vm := scheduleVM table verify
  let m := (requesting i).before vm Code.whirFirst b 0
  have step : vm.run Code.whirFirst ((requesting i).start b) 1 =
      Code.resume 54 54 ((table (bits i)).map (·,m)) := rfl
  rw [show 4 = 1+3 by rfl,Machine.run_add,step,h i]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem checked_path (h : Verified verify) :
    Code.Path (scheduleVM table verify) Code.whirFirst (supplied i) 1 (computed i) := by
  intro b
  let vm := scheduleVM table verify
  let m := (supplied i).before vm Code.whirFirst b 0
  have step : vm.run Code.whirFirst ((supplied i).start b) 1 =
      Code.resume 65 62
        ((verify (candidate i) (bits i) (m.slots 69) (m.slots 71)).map (·,m)) := rfl
  rw [step,h i]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Domains

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
