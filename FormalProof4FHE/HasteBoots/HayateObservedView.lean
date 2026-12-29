module
public import FormalProof4FHE.HasteBoots.HayateViewContext

@[expose] public section
/-!
# Combining the lookup and opening phases of a role

Only the earlier tapes, the headers and the parsed responses on the
two pages enter the construction. No selected address or matrix
weight identity is required as input.
-/
namespace FormalProof4FHE.HasteBoots.HayateObservedView

open HayateLocations (Version count keyCount)
open HayateProfiles (Tape)
open HayateHistory (Page)
open HayatePayload (Stream)
open HayateCircuit (Claim)
open HayateBundles (Tuple)
open HayateLoggedReader (Primary Secondary)
open HayateViewContext (rotate switch rotation_context switching_context)
open HayateNativeReader (Rotation Switch header)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMultiplicity (Provided)
open HayateParameterLog (Parameters)
open HayateCubic (Point)
open HayateGkr (Data)
open HayateRegistry (Registry)
open HayateLookupPoint (full)
open HayateViewRows (Realized)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {A : Type} {r k e start : ℕ} {v : Version} {prof : Protocol16BlowupProfile}
    {z : Page} {l : List Tape} {c : Claim k} {f : Claim k → A} {db : Cache} {pr : Parameters}
    {xs : Stream} {small : k ≤ 1024}

def MainView (v : Version) (m : Main prof (count v k)) (u : Key prof k)
    (size : count v k ≤ 138*1024+192) (small : k ≤ 1024)
    (jobs : Data (Tuple (count v k)) 17 (20+e)) (x : Point (20+e+1)) :=
  ∃ a : Registry (count v k) 18 (k*54) 17 (20+e),
    a.layout = HayateStack.roundOuter e ∧ a.data = jobs ∧
    (∀ gate, HayateMapping.Main v gate a) ∧ Realized a (HayateParcel.main m u size small) x

def KeyView (v : Version) (m : Main prof r) (u : Key prof k)
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (jobs : Data (Tuple (keyCount k)) 12 (10+e)) (x : Point (10+e+1)) :=
  ∃ a : Registry (keyCount k) 11 (k*25) 12 (10+e),
    a.layout = HayateStack.switching e ∧ a.data = jobs ∧
    (∀ gate : Fin k, HayateMapping.SwitchAt v gate a) ∧ Realized a (HayateParcel.key m u size small) x

theorem main {a : Primary v k} {b : Rotation (count v k) × A}
    (m : Main prof (count v k)) (u : Key prof k) (size : count v k ≤ 138*1024+192)
    (jobs : Data (Tuple (count v k)) 17 (20+e)) (x : Point (20+e+1))
    (fit : k ≤ 2^e) (point : List.ofFn x = full true k e l)
    (proof : Provided (rotationPlan v k e) xs 0 jobs.tasks)
    (ctx : rotate e start small f a z l = some b)
    (guard : HayateLoggedReader.main small pr e a db c z l)
    (head : header b.1.rows = HayateAnnouncements.header m.source)
    (sent : HayateNativeReader.rotate b.1 z 0 = some (HayateAnnouncements.main m 0)) :
    MainView v m u size small jobs x := by
  obtain ⟨h,⟨order,_,query⟩,_,w,eq,rows,mat⟩ := rotation_context ctx guard
  rw [eq] at head sent
  obtain ⟨ok,read⟩ := HayateViewScan.rotation m u size small head sent
  rw [rows] at ok read
  rw [mat] at read
  exact HayateLookupView.rotation _ jobs x point fit proof
    (HayateGeometryPlans.rotation_plan small h.header) ok order query read

theorem key {a : Secondary k} {b : Switch (keyCount k) × A}
    (m : Main prof r) (u : Key prof k) (size : r ≤ 138*1024+192)
    (jobs : Data (Tuple (keyCount k)) 12 (10+e)) (x : Point (10+e+1))
    (fit : k ≤ 2^e) (point : List.ofFn x = full false k e l)
    (proof : Provided (switchingPlan v k e) xs 1 jobs.tasks)
    (ctx : switch v e start small f a z l = some b)
    (guard : HayateLoggedReader.key small v pr e a db c z l)
    (head : header b.1.rows = HayateAnnouncements.header u.source)
    (sent : HayateNativeReader.switch b.1 z 0 = some (HayateAnnouncements.key u 0)) :
    KeyView v m u size small jobs x := by
  obtain ⟨h,⟨order,_,query⟩,w,eq,rows,mat⟩ := switching_context ctx guard
  rw [eq] at head sent
  obtain ⟨ok,read⟩ := HayateViewScan.switching m u size small head sent
  rw [rows] at ok read
  rw [mat] at read
  exact HayateLookupView.switching _ jobs x point fit proof
    (HayateGeometryPlans.switching_plan small h.header) ok order query read

end
end FormalProof4FHE.HasteBoots.HayateObservedView
