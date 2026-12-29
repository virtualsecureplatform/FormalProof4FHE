module
public import FormalProof4FHE.HasteBoots.HayateParameterBytes
public import FormalProof4FHE.HasteBoots.HayateStatementPair

@[expose] public section
/-!
# The parameter replies on a complete verifier run

The two source matrix identifiers already occur in the role logs.
The additional two matrix checks bind the helpers, including in
the stacked layout. The inner and outer hash inputs here refer to
the actual authentication contexts in the proof packet.
-/
namespace FormalProof4FHE.HasteBoots.HayateParameterReceipt

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open HayateDigestLog (Test logged asked matrixInput)
open HayateParameterLog (innerInput liftedInput)
open HayateParameterBytes (parameters)
open HayateProfileBytes (input)
open HayateSetupBytes (Setup Roots Receipts)
open HayateHistory (Page)
open HayateStatementReader (mainHeader keyHeader)
open HayateLoggedReader (rotationLog switchingLog)
open HayateParentBytes (Primary Secondary)
open HayateLocations (Version)
open HayateXofReader (Verifier)
open HayateArchive (book cache)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

variable {p : Protocol16BlowupProfile} {v : Version} {k r n : ℕ}
    {S : Type} {db : Cache} {e : ℕ} {z y : Page}

structure Extra (test : Test) (id : Digest) (x : Primary v k)
    (a : HayateAuthenticated.Main p r) (b : HayateAuthenticated.Key p k) : Prop where
  profile : test (input p) id
  mainHelper : test (matrixInput (parameters p).rotationHelper) (x.2.1 5)
  keyHelper : test (matrixInput (parameters p).switchingHelper) (x.2.1 16)
  inner : test (innerInput (parameters p).inner) a.inner
  lifted : test (liftedInput (parameters p).lifted) a.source.layout.ctx
  plain : test (innerInput (parameters p).plain) b.source.layout.ctx

variable (id : Digest) (x : Primary v k) (u : Secondary v k)
    (a : HayateAuthenticated.Main p r) (b : HayateAuthenticated.Key p k)

theorem all {d : Roots 2} {d' : Roots 12} {m w : Digest}
    (rot : rotationLog (logged db) (parameters p) e (mainHeader x d m) z)
    (sw : switchingLog (logged db) v (parameters p) e (keyHeader u d' w) y)
    (valid : HayatePublicClaim.validated x) (copy : HayatePublicClaim.repeated x u)
    (extra : Extra (logged db) id x a b) :
    Receipts (logged db) (parameters p) x.1 x.2.1 := by
  obtain ⟨_,_,⟨hr,_⟩,_⟩ := rot
  obtain ⟨_,⟨hs,_⟩,_⟩ := sw
  refine ⟨valid.1,hr.matrix,extra.mainHelper,?_,extra.keyHelper⟩
  have ok : logged db (matrixInput (parameters p).switching) u.1.1 := hs.matrix
  rw [copy.1] at ok
  exact ok

variable (machine : Verifier n S) (world : World) (s : S) (t : ℕ)

theorem extra :
    Extra (logged (cache (book machine world s t))) id x a b ↔
      Extra (asked machine world s t) id x a b := by
  have profile := HayateDigestLog.receipt machine world s t (input p) id
    (HayateProfileBytes.tagged p)
  constructor
  · intro h
    exact ⟨profile.mp h.profile,(HayateParameterLog.matrix ..).mp h.mainHelper,
      (HayateParameterLog.matrix ..).mp h.keyHelper,(HayateParameterLog.inner ..).mp h.inner,
      (HayateParameterLog.lifted ..).mp h.lifted,(HayateParameterLog.inner ..).mp h.plain⟩
  intro h
  exact ⟨profile.mpr h.profile,(HayateParameterLog.matrix ..).mpr h.mainHelper,
    (HayateParameterLog.matrix ..).mpr h.keyHelper,(HayateParameterLog.inner ..).mpr h.inner,
    (HayateParameterLog.lifted ..).mpr h.lifted,(HayateParameterLog.inner ..).mpr h.plain⟩

theorem matrices :
    Receipts (logged (cache (book machine world s t))) (parameters p) x.1 x.2.1 ↔
      Receipts (asked machine world s t) (parameters p) x.1 x.2.1 := by
  simp only [Receipts,HayateParameterLog.matrix]

end
end FormalProof4FHE.HasteBoots.HayateParameterReceipt
