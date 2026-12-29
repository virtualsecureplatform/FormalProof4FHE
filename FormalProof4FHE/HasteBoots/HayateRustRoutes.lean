module
public import FormalProof4FHE.HasteBoots.HayateRustAlarm
public import FormalProof4FHE.HasteBoots.HayateRustSoundness

@[expose] public section
/-!
# Families for the four actual schedules
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRoutes

open HayateRustBreach (Resolves bound failure)
open HayateRustEnvelope (Bounded)
open HayateRustInspection (Inspected Passed)
open HayateSecurity (fails)
open HayateLocations (count)
open HayatePublicStart (verifier start)
open HayateQueryEvents (Within)
open HayateReference (finish)
open HayateParameterBytes (parameters)
open HayatePreprocess (Setup cost)
open HayatePreprocessed (State)
open HayateLoggedReader (rotate switch)
open HayateStatementReader (rotation switching)
open HayateStatementWords (Key)
open HayateByteDomain (D X)
open HayateCircuit (Claim)
open HayateObserved (Packet)
open HayateNative (Batch Fused Prefixed Switching)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateCommands (Driver)
open HayateRustSelector (Detector)
open HayateRustAlarm (Permitted alarm permitted)
open HayateRustSoundness (readOne16 readOne17 readBatch16 readBatch17)
open HayateHalting (single batch)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {n g h : ℕ} {J : Type} (tag : Detector (D n) J) (idx : J)
    (prof : Protocol16BlowupProfile) (key : Key) (domain : 34 ≤ n)
variable {S B : Type} [Fintype B] [DecidableEq B]
    (d : Setup → Driver S) (steps : ℕ)
    (init : Work (D n) (X n) B → S) (limit : 1830 ≤ n) (calls : ℕ) (hc : calls ≤ 2^40)

include limit hc

theorem one16 :
    Permitted tag idx prof key d steps init calls
      (alarm tag idx domain prof key .fused 1 0 g h calls d steps init) := by
  refine permitted tag idx .fused _ _ _ _ domain key 0 rfl rfl limit d steps init calls g h
    (readOne16 prof key domain)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok)
    (by decide) (by decide)
    (HayateDrawCharges.one16 prof) ?_ ?_ hc single.1 single.2.2
  · exact fun t w _ _ _ ok => HayateNativeLeaves.one16 (pr := parameters prof)
      (a := rotation .fused 1 (by decide) key) t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.oneKey (pr := parameters prof)
      (a := switching .fused 1 (by decide) key) (v := .fused)
      t.1 t.2 (by decide : 162 ≤ 138*1024+192) false w ok

theorem protocol16 (u : Batch) :
    Permitted tag idx prof key d steps init calls
      (alarm tag idx domain prof key .fused u.gates u.bits g h calls d steps init) := by
  refine permitted tag idx .fused _ _ _ _ domain key u.bits rfl rfl limit d steps init calls g h
    (readBatch16 prof key domain u)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok)
    (by have := u.limits.1; omega) (by have := u.limits.1; omega)
    (HayateDrawCharges.protocol16 prof u) ?_ ?_ hc (batch u).1 (batch u).2.2
  · exact fun t w _ _ _ ok => HayateNativeLeaves.fused (pr := parameters prof)
      (a := rotation .fused u.gates u.size key) u t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.keys (pr := parameters prof)
      (a := switching .fused u.gates u.size key) (v := .fused) u
      t.1 t.2 u.limits.2.1 false w ok

theorem one17 :
    Permitted tag idx prof key d steps init calls
      (alarm tag idx domain prof key .prefixed 1 0 g h calls d steps init) := by
  refine permitted tag idx .prefixed _ _ _ _ domain key 0 rfl rfl limit d steps init calls g h
    (readOne17 prof key domain)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok)
    (by decide) (by decide)
    (HayateDrawCharges.one17 prof) ?_ ?_ hc single.2.1 single.2.2
  · exact fun t w _ _ _ ok => HayateNativeLeaves.one17 (pr := parameters prof)
      (a := rotation .prefixed 1 (by decide) key) t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.oneKey (pr := parameters prof)
      (a := switching .prefixed 1 (by decide) key) (v := .prefixed)
      t.1 t.2 (by decide : 156 ≤ 138*1024+192) true w ok

theorem protocol17 (u : Batch) :
    Permitted tag idx prof key d steps init calls
      (alarm tag idx domain prof key .prefixed u.gates u.bits g h calls d steps init) := by
  refine permitted tag idx .prefixed _ _ _ _ domain key u.bits rfl rfl limit d steps init calls g h
    (readBatch17 prof key domain u)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok)
    (by have := u.limits.1; omega) (by have := u.limits.1; omega)
    (HayateDrawCharges.protocol17 prof u) ?_ ?_ hc (batch u).2.1 (batch u).2.2
  · exact fun t w _ _ _ ok => HayateNativeLeaves.prefixed (pr := parameters prof)
      (a := rotation .prefixed u.gates u.size key) u t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.keys (pr := parameters prof)
      (a := switching .prefixed u.gates u.size key) (v := .prefixed) u
      t.1 t.2 u.limits.2.2 true w ok


theorem fixed (ver : HayateLocations.Version) (k : ℕ) (pos : 1 ≤ k) (small : k ≤ 1024) :
    Permitted tag idx prof key d steps init calls
      (alarm tag idx domain prof key ver k (Nat.clog 2 k) g h calls d steps init) := by
  cases k with
  | zero => omega
  | succ pred =>
    by_cases single : pred = 0
    · subst pred
      rw [Nat.clog_one_right]
      cases ver
      · exact one16 tag idx prof key domain d steps init limit calls hc
      exact one17 tag idx prof key domain d steps init limit calls hc
    obtain ⟨u,rfl,bits⟩ := HayateRustScript.batch_exists (k := pred) (by omega) small
    rw [← bits]
    cases ver
    · exact protocol16 tag idx prof key domain d steps init limit calls hc u
    exact protocol17 tag idx prof key domain d steps init limit calls hc u

end
end FormalProof4FHE.HasteBoots.HayateRustRoutes
