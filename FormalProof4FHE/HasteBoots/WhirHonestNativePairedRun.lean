module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSwitchSelect
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedPrice

@[expose] public section
/-! Joint prelude and both compact checks on the same random oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePairedRun
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeSelect (select)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeMinePlan (Packet)
open WhirHonestNativeMineBound (Ready)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeCoverage (replay)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestQueryInputs (fixed)
open WhirHonestQuerySchedule (Job)
open WhirHonestNativeTaped (package Recorded)
open WhirLookupRegistration (monitor monitored)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (v : Blinding 186) (u : Blinding 25)
local notation "L" => install v l
local notation "H" => install u r
local notation "S" => select t x y c d e L H a first second
open WhirHonestNativeMineSelect (pick small selected)
open WhirHonestNativeShared (Success)
open WhirHonestNativeMineBound (Pass)
open WhirHonestNativeRegistry (main smallRows)
open WhirHonestCompleteClear (Safe)
open WhirHonestNativeMinePrefix (log)
open WhirHonestNativePairedPrice (extra)
open WhirHonestMining (Good)
open WhirMainStages (bits)
open MeasureTheory

local notation "P" => pick t x y c d e l r a first second v u

local notation "Q" => WhirHonestNativeSwitchSelect.pick t x y c d e l r a first second v u
local notation "B" => WhirHonestNativeMinePlan.search t x y c.lc c.profile (bits c.pow18) c.first 9 v
local notation "K" => WhirHonestNativeSwitchPacket.search t x y c.rc c.profile (bits c.pow18) c.second 9 u

structure Both (w : World) : Prop where
  prelude : Success t x y c d e L H a first second w
  rotation : Pass t x y c.lc c.profile (bits c.pow18) c.first v w (value P w)
  switching : WhirHonestNativeSwitchPacket.Pass t x y c.rc c.profile (bits c.pow18)
    c.second 9 u (value Q w) w

def Clean (w : World) :=
  WhirTableSlots.Valid (main t x y w c.lc) (2^39) ∧
  Safe c.profile 9 w (log P B w) ∧
  Safe c.profile 9 w (log Q K w) ∧ Good (if c.pow18 then 18 else 17) 267 w

private theorem clear {X Y : Type} (pr : NativeRootMessage.Digest)
    (p : OracleProgram.Program X) (f : X → OracleProgram.Program Y) :
    law {w | ¬ Safe pr 9 w (log p f w)} ≤ WhirHonestCompleteClear.risk 9 (2^47) :=
  WhirHonestCompleteClear.bound pr 9 OracleProgramMachine.step (OracleProgram.bind p f) (2^47)

theorem risk :
    law {w | ¬ Clean t x y c d e l r a first second v u w} ≤ extra := by
  have br := clear c.profile P B
  have ks := WhirHonestNativeMinePrefix.bound Q K c.profile 9 (bits c.pow18)
  have groups := WhirHonestNativeGroupLayout.numeric t x y c.lc
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add groups
    ((measure_union_le _ _).trans (add_le_add br ks))))
  intro w bad
  by_cases valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39)
  · by_cases safe : Safe c.profile 9 w (log P B w)
    · exact Or.inr (Or.inr (fun h => bad ⟨valid,safe,h⟩))
    · exact Or.inr (Or.inl safe)
  · exact Or.inl valid

theorem verified (ld : l.source.src.v = rows t x y) (rd : r.source.src.v = smallRows t x y)
    (plain : v.rows = 0) (w : World) (hit : Success t x y c d e L H a first second w)
    (safe : Clean t x y c d e l r a first second v u w) :
    Both t x y c d e l r a first second v u w := by
  obtain ⟨valid,bl,dr,good⟩ := safe
  refine ⟨hit,?_,?_⟩
  · exact WhirHonestNativeMineBound.run t x y c.lc c.profile (bits c.pow18) c.first v P w _
      plain (WhirHonestNativeMinePrelude.price t x y c d e l r a first second v u w) rfl
      (WhirHonestNativeMinePrelude.assigned t x y c d e l r a first second v u ld w hit)
      valid bl good
  · exact WhirHonestNativeSwitchPacket.run t x y c.rc c.profile (bits c.pow18) c.second 9 u _ w Q
      (by decide) (by decide) (WhirHonestNativeSwitchSelect.price t x y c d e l r a first second v u w)
      rfl (WhirHonestNativeSwitchSelect.assigned t x y c d e l r a first second v u w rd hit) dr good

theorem bound (ld : l.source.src.v = rows t x y) (rd : r.source.src.v = smallRows t x y)
    (plain : v.rows = 0) :
    law {w | ¬ Both t x y c d e l r a first second v u w} ≤ 1 / 2^128 := by
  let conf := WhirHonestNativeConfig.build c d e L H a first second
  let req := setup t x y conf
  let ok := ready t x y conf
  have limit := WhirHonestNativePairedPrice.total
    (WhirHonestNativeSample.publicPlan req ok t x y) req ok WhirHonestLayout.standalone
    (WhirHonestNativeRun.calibrated t x y conf) rfl
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (WhirHonestNativeShared.raw t x y c d e L H a first second)
      (risk t x y c d e l r a first second v u)).trans limit))
  intro w bad
  by_cases h : Success t x y c d e L H a first second w
  · exact Or.inr (fun safe => bad (verified t x y c d e l r a first second v u ld rd plain w h safe))
  · exact Or.inl h
end
end FormalProof4FHE.HasteBoots.WhirHonestNativePairedRun
