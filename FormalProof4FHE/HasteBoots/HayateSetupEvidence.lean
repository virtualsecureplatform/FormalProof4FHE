module
public import FormalProof4FHE.HasteBoots.HayateRootEvidence
public import FormalProof4FHE.HasteBoots.HayateParameterReceipt

@[expose] public section
/-!
# Root slices and matrix contexts for an externally supplied setup

Comparing the complete setup bytes determines the identifier and
both keys. In particular the rotation key occurs between the first
witness group and the trailer on the direct path.
-/
namespace FormalProof4FHE.HasteBoots.HayateSetupEvidence

open NativeRootMessage (Digest)
open HayateSetupBytes (Setup expected)
open HayateParameterBytes (parameters)
open HayateParameterReceipt (Extra)
open HayateRootEvidence (Connected mainOffset keyOffset)
open HayateParentBytes (Primary Secondary)
open HayateLocations (Version)
open HayateDigestLog (Test matrixInput)
open HayateHistory (Page)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {v : Version} {k r : ℕ} {prof : Protocol16BlowupProfile}
    {small : k ≤ 1024} {p q : Page} {x : Primary v k} {y : Secondary v k}
    {m : Main prof r} {w : Key prof k} {test : Test}
    {d e : Digest} {s t : Setup}

theorem first (d : Digest) (s : Setup) : (expected d s).take 64 = List.ofFn d := by
  have len : (List.ofFn d).length = 64 := List.length_ofFn
  simp only [expected,NativeByteCodec.digest_encode,List.append_assoc]
  have head (ys : InputIndexedOracle.Input) : (List.ofFn d ++ ys).take 64 = List.ofFn d := by
    simpa only [len] using (List.take_left (l₁ := List.ofFn d) (l₂ := ys))
  exact head _

theorem unique (eq : expected d s = expected e t) : d = e ∧ s = t := by
  have h := congrArg (List.take 64) eq
  rw [first,first] at h
  obtain rfl := List.ofFn_injective h
  exact ⟨rfl,HayateSetupBytes.expected_inj _ eq⟩

structure Bound (test : Test) (prof : Protocol16BlowupProfile) (d : Digest) (s : Setup)
    (x : Primary v k) (y : Secondary v k) (m : Main prof r) (w : Key prof k) : Prop where
  setup : x.1 = s
  copy : y.1 = s.2.2
  profile : test (HayateProfileBytes.input prof) d
  rotation : ((List.ofFn m.source.layout.commit).drop (mainOffset v k)).take 16 =
    List.ofFn s.1
  switching : ((List.ofFn w.source.layout.commit).drop (keyOffset v k)).take 13 =
    List.ofFn s.2.2.2
  main : ∀ i : Fin 17, test (matrixInput (if i.val < 11 then
      (if i.val = 5 then (parameters prof).rotationHelper else (parameters prof).rotation)
      else if i.val = 16 then (parameters prof).switchingHelper else (parameters prof).switching))
    (x.2.1 i)
  key : ∀ i : Fin 6, test (matrixInput (if i.val = 5 then
      (parameters prof).switchingHelper else (parameters prof).switching)) (y.2.1 i)

theorem bound (eq : expected e s = expected d x.1) (copy : HayatePublicClaim.repeated x y)
    (connected : Connected small p q x y m w)
    (extra : Extra test d x m w)
    (receipts : HayateSetupBytes.Receipts test (parameters prof) x.1 x.2.1) :
    e = d ∧ Bound test prof e s x y m w := by
  obtain ⟨rfl,rfl⟩ := unique eq
  obtain ⟨_,_,roots⟩ := connected
  obtain ⟨a,b⟩ := HayateRootEvidence.keys _ _ _ _ _ _ _ roots copy
  refine ⟨rfl,rfl,copy.1,extra.profile,a,b,HayateSetupBytes.positions _ _ _ _ receipts,?_⟩
  intro i
  rw [copy.2.1]
  exact HayateSetupBytes.switch_positions _ _ _ _ receipts i

end
end FormalProof4FHE.HasteBoots.HayateSetupEvidence
