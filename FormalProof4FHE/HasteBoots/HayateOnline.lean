module
public import FormalProof4FHE.HasteBoots.HayatePreprocessed

@[expose] public section
/-!
# Online pages after trusted key generation

This is the numerical page test with the public-row opening
removed. The openings of sampled positions remain mandatory.
The missing term is derived from the stored setup in the paired
test. No verifier input supplies a complete public-key path.
-/
namespace FormalProof4FHE.HasteBoots.HayateOnline

open HayateByteDomain (left)
open HayateNamed (aligned passes)
open HayateLookupRequests (Spec)
open HayateLeafPages (Equations Pages)
open HayateOpeningIndex (beginAt)
open HayateCommitted (suffix)
open HayateStage (mainBill keyBill)
open HayateArchive (Book State cache ids tapes flagged)
open HayateObserved (Packet)
open HayateClaimBinding (Binding)
open HayateHistory (read)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Collision)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update result)
open HayatePublication (Index)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents sent)
open HayateExecution (bill)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

section Role
variable {P X Y : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}

variable {w : ℕ} (spec : Fin (j+1) → Spec w) (lift : Bool)

variable {m : ℕ} (rule : Binding s f) (x : s.Source) (p : P) (claim : Claim k)
    (rdr : Book m) (domain : 34 ≤ m) (off : ℕ)

def online :=
  let l := tapes rdr domain off (bill v)
  let t := s.wrap x
  aligned (v := v) t p l ∧
  t.sent.check.verify (cache rdr) (suffix (v p) l) ∧
  ∀ i : Index v, ∃ z,
    (read (left m (ids rdr domain off (bill v) i))).read (cache rdr) = some z ∧
    rule.present (cache rdr) claim z (l.take i.val) ∧
    rule.parse i z (l.take i.val) = some (sent s f x p (l.take i.val)) ∧
    (i.val = beginAt xs j n ys → Equations spec lift (v p) l z)

theorem split :
    HayateLeafCheck.inspected spec lift rule x p claim rdr domain off ↔
      online spec lift rule x p claim rdr domain off ∧
      (s.wrap x).pins (rule.pub claim) (cache rdr) := by
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,b,d⟩,c⟩
  rintro ⟨⟨a,b,d⟩,c⟩
  exact ⟨a,b,c,d⟩

end Role

open HayatePreprocess (Setup prepare program)
open HayateHashProgram (Loaded)
open HayateDigestLog (logged)
open HayateLocations (Version count)
open HayateParameterReceipt (Extra)
open HayateParentBytes (Primary)
open HayateKeyMatch (Matches)
open HayateStatementWords (Key)
open InputIndexedOracle (World)

variable {k : ℕ} {P P' : Type} {prof : Protocol16BlowupProfile} (ver : Version)
    (pk : Key) (t : HayateOnce.Proof P P' prof (count ver k) k)

structure Compared (ver : Version) (setup : Setup)
    (t : HayateOnce.Proof P P' prof (count ver k) k) (x : Primary ver k) : Prop where
  keys : Matches ver setup t.main t.key
  publicData : x.1 = setup.1.setup setup.2
  rotationHelper : x.2.1 5 = setup.1.rotationHelper
  switchingHelper : x.2.1 16 = setup.1.switchingHelper
  inner : t.main.inner = setup.1.inner

theorem extra (x : Primary ver k) (w : World) (db : WhirMultiProof.Cache)
    (h : Loaded w (program prof pk) (logged db))
    (same : Compared ver (prepare prof pk w) t x) :
    Extra (logged db) (prepare prof pk w).1.profile x t.main t.key := by
  have yes := (HayatePreprocess.loaded prof pk w h).1
  refine ⟨yes 0,?_,?_,?_,?_,?_⟩
  · rw [same.rotationHelper]
    exact yes 2
  · rw [same.switchingHelper]
    exact yes 4
  · rw [same.inner]
    exact yes 5
  · rw [same.keys.mainCtx]
    exact yes 6
  rw [same.keys.keyCtx]
  exact yes 7

end
end FormalProof4FHE.HasteBoots.HayateOnline
