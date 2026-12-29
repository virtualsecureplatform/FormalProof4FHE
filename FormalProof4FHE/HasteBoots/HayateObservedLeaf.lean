module
public import FormalProof4FHE.HasteBoots.HayateOpenedLeaf
public import FormalProof4FHE.HasteBoots.HayateObservedView

@[expose] public section
/-!
# Leaf authentication from the opening phase
-/
namespace FormalProof4FHE.HasteBoots.HayateObservedLeaf

open HayateRole (Certified)
open HayateGkr (Output)
open HayateTerminalLeaf (Check)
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
open HayateGkr (Data)
open HayateLookupPoint (full)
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

theorem main {a : Primary v k} {b : Rotation (count v k) × A}
    (m : Main prof (count v k)) (u : Key prof k) (size : count v k ≤ 138*1024+192)
    (jobs : Data (Tuple (count v k)) 17 (20+e)) (out : Output 17 (20+e))
    (fit : k ≤ 2^e) (point : List.ofFn out.tree.point = full true k e l)
    (proof : Provided (rotationPlan v k e) xs 0 jobs.tasks)
    (ctx : rotate e start small f a z l = some b)
    (guard : HayateLoggedReader.main small pr e a db c z l)
    (head : header b.1.rows = HayateAnnouncements.header m.source)
    (sent : HayateNativeReader.rotate b.1 z 0 = some (HayateAnnouncements.main m 0))
    (check : Check HayateLookupRequests.main z true out) (final : Cache) :
    Certified ((HayateParcel.main m u size small).found final).stage jobs out := by
  obtain ⟨h,⟨order,_,query⟩,layout,w,eq,rows,mat⟩ := rotation_context ctx guard
  rw [eq] at head sent
  obtain ⟨ok,read⟩ := HayateViewScan.rotation m u size small head sent
  rw [rows] at ok read
  rw [mat] at read
  exact HayateOpenedLeaf.rotation _ jobs out point fit proof
    (HayateGeometryPlans.rotation_plan small h.header) layout ok order query read check final

theorem key {a : Secondary k} {b : Switch (keyCount k) × A}
    (m : Main prof r) (u : Key prof k) (size : r ≤ 138*1024+192)
    (jobs : Data (Tuple (keyCount k)) 12 (10+e)) (out : Output 12 (10+e))
    (fit : k ≤ 2^e) (point : List.ofFn out.tree.point = full false k e l)
    (proof : Provided (switchingPlan v k e) xs 1 jobs.tasks)
    (ctx : switch v e start small f a z l = some b)
    (guard : HayateLoggedReader.key small v pr e a db c z l)
    (head : header b.1.rows = HayateAnnouncements.header u.source)
    (sent : HayateNativeReader.switch b.1 z 0 = some (HayateAnnouncements.key u 0))
    (check : Check HayateLookupRequests.key z false out) (final : Cache) :
    Certified ((HayateParcel.key m u size small).found final).stage jobs out := by
  obtain ⟨h,⟨order,_,query⟩,w,eq,rows,mat⟩ := switching_context ctx guard
  rw [eq] at head sent
  obtain ⟨ok,read⟩ := HayateViewScan.switching m u size small head sent
  rw [rows] at ok read
  rw [mat] at read
  exact HayateOpenedLeaf.switching _ jobs out point fit proof
    (HayateGeometryPlans.switching_plan small h.header) ok order query read check final

end
end FormalProof4FHE.HasteBoots.HayateObservedLeaf
