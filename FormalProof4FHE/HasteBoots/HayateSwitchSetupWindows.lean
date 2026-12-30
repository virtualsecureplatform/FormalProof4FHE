module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupLoop

@[expose] public section
/-! Execute the sliding two-stage consistency assertions and recover the installed stages and setup tag. -/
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

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open NativeTranscript (utf8)
open Parameters (limb)
variable (H : Bytes → Digest)
variable (buf : Bytes) (ss : List StageData) (xs : SourceWords)

def compatible : List StageData → Prop
  | s::t::ts => s.plan.k = (t.plan.k * t.rows) % 2^64 ∧ compatible (t::ts)
  | _ => True

theorem compatible_indices (a : Setup) (role : Bool) :
    compatible ((indices role).map (stageAt a)) := by
  cases role <;> simp only [indices,List.map_cons,List.map_nil,compatible,stageAt,planAt] <;>
    repeat' constructor

def checking (ts : List StageData) : Entry :=
  ⟨27,[(5,hashState buf),(11,stages ss),(98,windows ts)],xs⟩

def readInstalled (v : V) : Option Installed := do
  let .custom (.stages ts) := v.field 0 | none
  let .custom (.digest tag) := v.field 1 | none
  pure ⟨ts,tag⟩

def installed (v : V) (rest : SourceWords) :=
  readInstalled v = some ⟨ss,H buf⟩ ∧ rest = xs

theorem window_step (s t : StageData) (ts : List StageData)
    (h : s.plan.k = (t.plan.k * t.rows) % 2^64) :
    Code.Path (buildVM H) Code.buildSetup (checking buf ss xs (s::t::ts)) 7
      (checking buf ss xs (t::ts)) := by
  intro b
  let e := checking buf ss xs (s::t::ts)
  let m := e.before (buildVM H) Code.buildSetup b 5
  have step : (buildVM H).run Code.buildSetup (e.start b) 6 =
      .atBlock (if decide (s.plan.k = (t.plan.k * t.rows) % 2^64) then 49 else 50) m := rfl
  rw [show 7 = 6+1 by rfl,Machine.run_add,step,decide_eq_true h,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem window_path (ts : List StageData) (h : compatible ts) :
    Code.Total (buildVM H) Code.buildSetup (checking buf ss xs ts) (7*(ts.length-1)+4)
      (installed H buf ss xs) := by
  induction ts with
  | nil => exact fun b => ⟨_,_,rfl,rfl,rfl⟩
  | cons s ts ih =>
    cases ts with
    | nil => exact fun b => ⟨_,_,rfl,rfl,rfl⟩
    | cons t ts =>
      rw [compatible] at h
      exact (ih h.2).after (window_step H buf ss xs s t ts h.1) (by
        simp only [List.length_cons]; omega)

theorem after_stages (h : compatible ss) :
    Code.Total (buildVM H) Code.buildSetup (outer buf ss [] xs) (6+(7*(ss.length-1)+4))
      (installed H buf ss xs) := by
  refine (window_path H buf ss xs ss h).after (n := 6) ?_ le_rfl
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
