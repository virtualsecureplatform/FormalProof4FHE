module
public import FormalProof4FHE.HasteBoots.HayateSetupEvidence

@[expose] public section
/-!
# Public setup as a function of the byte oracle

The eight reads are in the order of the native parameter test.
Only the two lists of key roots are supplied separately. No digest
has to be chosen before the random function is sampled.
-/
namespace FormalProof4FHE.HasteBoots.HayateOracleSetup

open InputIndexedOracle (Input World block)
open NativeRootMessage (Digest)
open HayateSetupBytes (Roots Setup expected mainContexts keyContexts Receipts)
open HayateParameterReceipt (Extra)
open HayateRootEvidence (Connected mainOffset keyOffset)
open HayateParentBytes (Primary Secondary)
open HayateLocations (Version)
open HayateDigestLog (asked matrixInput)
open HayateParameterBytes (inputs parameters)
open HayateParameterLog (innerInput liftedInput)
open HayateHistory (Page)
open HayateAuthenticated (Main Key)
open HayateXofReader (Verifier)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

abbrev Keys := Roots 16 × Roots 13

structure Answers where
  profile : Digest
  rotation : Digest
  rotationHelper : Digest
  switching : Digest
  switchingHelper : Digest
  inner : Digest
  lifted : Digest
  plain : Digest

def decode : List Digest → Option Answers
  | [id,a,b,c,d,e,f,g] => some ⟨id,a,b,c,d,e,f,g⟩
  | _ => none

def Answers.setup (a : Answers) (roots : Keys) : Setup :=
  (roots.1,a.rotation,a.switching,roots.2)

def Answers.public (a : Answers) (roots : Keys) := expected a.profile (a.setup roots)

theorem Answers.unique {a b : Answers} {roots other : Keys}
    (eq : a.public roots = b.public other) :
    a.profile = b.profile ∧ roots = other ∧ a.rotation = b.rotation ∧ a.switching = b.switching := by
  obtain ⟨id,h⟩ := HayateSetupEvidence.unique eq
  obtain ⟨left,r,right,s⟩ : roots.1 = other.1 ∧ a.rotation = b.rotation ∧
      a.switching = b.switching ∧ roots.2 = other.2 := by
    simpa only [setup,Prod.mk.injEq] using h
  exact ⟨id,Prod.ext left s,r,right⟩

def hash (world : World) (x : Input) := block world x 0 64

def compute (world : World) (prof : Protocol16BlowupProfile) : Answers :=
  let p := parameters prof
  ⟨hash world (HayateProfileBytes.input prof),
    hash world (matrixInput p.rotation),hash world (matrixInput p.rotationHelper),
    hash world (matrixInput p.switching),hash world (matrixInput p.switchingHelper),
    hash world (innerInput p.inner),hash world (liftedInput p.lifted),
    hash world (innerInput p.plain)⟩

theorem decoded (world : World) (prof : Protocol16BlowupProfile) :
    decode ((inputs prof).map (hash world)) = some (compute world prof) := rfl

variable {v : Version} {k r n : ℕ} {prof : Protocol16BlowupProfile}
    {small : k ≤ 1024} {p q : Page} {x : Primary v k} {y : Secondary v k}
    {m : Main prof r} {w : Key prof k} {id : Digest}
    {S : Type} {machine : Verifier n S} {world : World} {init : S} {j : ℕ}

def keys (s : Setup) : Keys := (s.1,s.2.2.2)

structure Named (a : Answers) (roots : Keys) (id : Digest) (x : Primary v k) (y : Secondary v k)
    (m : Main prof r) (w : Key prof k) : Prop where
  profile : id = a.profile
  primary : x.1 = a.setup roots
  secondary : y.1 = (a.setup roots).2.2
  rotation : ((List.ofFn m.source.layout.commit).drop (mainOffset v k)).take 16 =
    List.ofFn roots.1
  switching : ((List.ofFn w.source.layout.commit).drop (keyOffset v k)).take 13 =
    List.ofFn roots.2
  main : x.2.1 = mainContexts (a.setup roots) a.rotationHelper a.switchingHelper
  key : y.2.1 = keyContexts (a.setup roots).2.2 a.switchingHelper
  inner : m.inner = a.inner
  lifted : m.source.layout.ctx = a.lifted
  plain : w.source.layout.ctx = a.plain

theorem named (copy : HayatePublicClaim.repeated x y)
    (connected : Connected small p q x y m w)
    (extra : Extra (asked machine world init j) id x m w)
    (receipts : Receipts (asked machine world init j) (parameters prof) x.1 x.2.1) :
    Named (compute world prof) (keys x.1) id x y m w := by
  let a := compute world prof
  obtain ⟨_,_,roots⟩ := connected
  obtain ⟨hr,hs⟩ := HayateRootEvidence.keys _ _ _ _ _ _ _ roots copy
  obtain ⟨all,rot,rh,sw,sh⟩ := receipts
  have ha : x.1.2.1 = a.rotation := rot.1
  have hb : x.1.2.2.1 = a.switching := sw.1
  have hc : x.2.1 5 = a.rotationHelper := rh.1
  have hd : x.2.1 16 = a.switchingHelper := sh.1
  have hx : x.1 = a.setup (keys x.1) := by
    exact Prod.ext rfl (Prod.ext ha (Prod.ext hb rfl))
  refine ⟨extra.profile.1,hx,copy.1.trans (congrArg (fun s : Setup => s.2.2) hx),
    hr,hs,?_,?_,extra.inner.1,extra.lifted.1,extra.plain.1⟩
  · exact all.trans (congrArg₃ hx hc hd)
  exact copy.2.1.trans (congrArg₂ keyContexts (congrArg (fun s : Setup => s.2.2) hx) hd)

theorem Named.public {a : Answers} {roots : Keys} (h : Named a roots id x y m w) :
    expected id x.1 = a.public roots := by
  rw [h.profile,h.primary]
  rfl

theorem Named.pinned {a : Answers} {roots other : Keys} (h : Named a roots id x y m w)
    (eq : a.public other = expected id x.1) : Named a other id x y m w := by
  obtain rfl := (Answers.unique (eq.trans h.public)).2.1
  exact h

end
end FormalProof4FHE.HasteBoots.HayateOracleSetup
