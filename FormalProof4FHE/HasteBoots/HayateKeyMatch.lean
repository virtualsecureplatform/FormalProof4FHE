module
public import FormalProof4FHE.HasteBoots.HayatePreprocess

@[expose] public section
/-!
# Checking the two generated key sections against an opening

This comparison uses the table counts, heights, group contexts
and key commitment slices. The opening proof supplies the actual
descriptor and path checks. No public-row opening is an input.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyMatch

open InputIndexedOracle (World)
open WhirMultiProof (Cache Collision)
open HayateHashProgram (Loaded)
open HayateOracleSetup (Answers Keys compute)
open HayateDigestLog (logged)
open HayateLocations (Version count keyCount)
open HayateRootEvidence (mainOffset keyOffset)
open HayatePreprocess (Setup prepare program)
open HayateGeometry (height tables)
open HayateStatementWords (Key)
open HayateAuthenticated (Main)
open HayatePins (Confirmed)
open HayateEta (beta)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000

variable {p : Protocol16BlowupProfile} {k : ℕ} (v : Version) (pk : Key)
    (a : Main p (count v k)) (c : HayateAuthenticated.Key p k)

structure Matches (v : Version) (setup : Setup)
    (a : Main p (count v k)) (c : HayateAuthenticated.Key p k) : Prop where
  rows : List.ofFn a.source.layout.rows =
    List.ofFn (fun i : Fin (tables v k) => height v k i.val)
  mainCtx : a.source.layout.ctx = setup.1.lifted
  keyCtx : c.source.layout.ctx = setup.1.plain
  rotation : ((List.ofFn a.source.layout.commit).drop (mainOffset v k)).take 16 =
    List.ofFn setup.2.1
  switching : ((List.ofFn c.source.layout.commit).drop (keyOffset v k)).take 13 =
    List.ofFn setup.2.2

theorem from_named {x : HayateParentBytes.Primary v k} {y : HayateParentBytes.Secondary v k}
    {small : k ≤ 1024} {l u : HayateHistory.Page} {id : NativeRootMessage.Digest}
    {setup : Setup} (ok : HayateOracleSetup.Named setup.1 setup.2 id x y a c)
    (connected : HayateRootEvidence.Connected small l u x y a c) :
    Matches v setup a c := by
  obtain ⟨_,_,h⟩ := connected
  exact ⟨(HayateRootEvidence.geometry _ _ _ _ _ _ _ h).1,ok.lifted,ok.plain,
    ok.rotation,ok.switching⟩

variable (w : World) (db : Cache) (free : ¬ Collision db)
    (load : Loaded w (program p pk) (logged db)) (h : Matches v (prepare p pk w) a c)

include free load h
theorem rotation {ix : List ℕ} (valid : a.blocks.check db ix) :
    Confirmed a.blocks (HayatePcs.mainCode p) (HayatePackedBlindKey.pub v k pk.blind) db := by
  obtain ⟨idx,area⟩ := HayateKeySections.rotation v a.source _ h.rows h.rotation
  have ctx : a.source.layout.ctx = (compute w p).lifted := h.mainCtx
  refine HayateGroupPins.confirmed (g := 16) (h := 6) a.blocks (HayatePcs.params p) w db (by decide)
    (by decide) (HayatePackedBlindKey.words pk.blind) (HayatePackedPublic.main v k)
    idx ?_ ?_ free valid ?_ (by decide)
  · rw [ctx]
    exact area
  · rw [ctx]
    exact (HayatePreprocess.loaded p pk w load).2.1
  cases p <;> decide +kernel

theorem switching {ix : List ℕ} (valid : c.blocks.check db ix) :
    Confirmed c.blocks (HayateKey.code p) (HayatePackedSwitching.pub v k pk.switching) db := by
  obtain ⟨idx,area⟩ := HayateKeySections.switching v c.source _ h.switching
  have ctx : c.source.layout.ctx = (compute w p).plain := h.keyCtx
  refine HayateGroupPins.confirmed (g := 13) (h := 1) c.blocks (HayateKey.params p) w db (by decide)
    (by decide) (HayatePackedSwitching.words pk.switching) (HayatePackedPublic.key v k)
    idx ?_ ?_ free valid ?_ (by decide)
  · rw [ctx]
    exact area
  · rw [ctx]
    exact (HayatePreprocess.loaded p pk w load).2.2
  cases p <;> decide +kernel

theorem both (small : k ≤ 1024) {xs ys : List HayateProfiles.Tape}
    (first : a.check.verify db xs) (second : (c.check small).verify db ys) :
    Confirmed a.blocks (HayatePcs.mainCode p) (HayatePackedBlindKey.pub v k pk.blind) db ∧
    Confirmed c.blocks (HayateKey.code p) (HayatePackedSwitching.pub v k pk.switching) db := by
  obtain ⟨_,ha⟩ := HayateFrontCheck.main a _ _ first
  obtain ⟨_,hc⟩ := HayateFrontCheck.key c small _ _ second
  exact ⟨rotation v pk a c w db free load h ha,switching v pk a c w db free load h hc⟩

end
end FormalProof4FHE.HasteBoots.HayateKeyMatch
