module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceQueryLoops

@[expose] public section
/-! Every successful recursive execution stabilizes on the adaptive byte machine. Fuel, call depth and answer lengths are internal to the simulation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
open Filter HayateRustUllbc
open Wire (Bytes)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcResult (Payload)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed.Adaptive (Program thenSome)
open HayateWide (Reads)

namespace MachineCode
namespace Queries
variable {L i j visits fuel depth d n : ℕ} {S X Y : Type} {w : World}
    {x y z : S} {v : X} {b : Y} {lib : Imports S}
    {mem current after post : Heap} {req : Request} {ans : Reply} {pc : Option Nat}
    {raw : BasicBlock} {inv : Invocation} {exit : End} {xs : List Datum}
    {charge : S → ℕ} {track : S → List Bytes}
variable {api : Library L S} {h : Handler S} {callers : ℕ → ℕ → Service L S}

def Complete (charge : S → ℕ) (w : World) (api : Library L S)
    (lib : Imports S) (fuel depth : ℕ) (track : S → List Bytes := fun _ => []) :=
  ∀ i x mem xs ans y, children lib fuel depth i x mem xs = some (ans,y) →
    ∀ᶠ d in atTop, ∀ f t, fuel ≤ f → depth ≤ t →
      Reaches charge w d (stack api f t i x mem xs) x ans y track

namespace Implements
variable (ok : Implements charge w api lib track)
include ok

theorem routed (child : Complete charge w api lib fuel depth track) :
    Serves charge w (handler lib fuel depth) (fun f t => route api (stack api f t)) fuel depth track := by
  intro i j x mem req ans y issued
  unfold handler dispatch at issued
  cases localCall : implementation i j req.func with
  | some k =>
    rw [localCall] at issued
    simpa only [route,localCall] using child k x mem req.values ans y issued
  | none =>
    rw [localCall] at issued
    cases result : Results.lookup req.invocation.func with
    | none =>
      rw [result] at issued
      filter_upwards [ok.foreign _ _ _ _ _ _ _ issued] with d hd
      intro f t _ _
      simpa only [route,localCall,result] using hd
    | some p =>
      obtain ⟨id,op⟩ := p
      rw [result,ok.payload] at issued
      obtain ⟨v,h,eq⟩ := Option.map_eq_some_iff.mp issued
      cases eq
      apply Eventually.of_forall
      intro d f t _ _
      simp only [route,localCall,result,h,Option.map_some]
      exact pure_return rfl

theorem complete (fuel depth : ℕ) : Complete charge w api lib fuel depth track := by
  induction depth with
  | zero =>
    intro i x mem xs ans y h
    contradiction
  | succ depth ih =>
    intro i x mem xs ans y h
    obtain ⟨post,frame⟩ := child_iff.mp h
    filter_upwards [loop_ok (ok.routed ih) frame.ran] with d calls
    intro f t fv tv
    obtain _|t := t
    · omega
    simp only [stack,frame.top,frame.size,and_self,ite_true,←ok.cleanup]
    refine (calls f t f fv (Nat.le_of_succ_le_succ tv) fv).sequence ?_
    apply pure_return
    rw [frame.returned]
    rfl

theorem search_ok (run : children lib fuel depth i x mem xs = some (ans,y)) :
    Delivers charge w (search api i x mem xs) x ans y track := by
  filter_upwards [ok.complete fuel depth i x mem xs ans y run,
    eventually_ge_atTop fuel,eventually_ge_atTop depth] with d hit fv tv
  exact hit d d fv tv

theorem return_ok (run : children lib fuel depth i x mem xs = some (ans,y)) :
    (search api i x mem xs).Gives w (some (ans,y)) (charge y - charge x) :=
  (ok.search_ok run).gives

end Implements

end Queries

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
