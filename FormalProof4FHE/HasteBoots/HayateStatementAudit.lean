module
public import FormalProof4FHE.HasteBoots.HayateStatementEvidence
public import FormalProof4FHE.HasteBoots.HayateOpeningPage

@[expose] public section
/-!
# Binding the two frame comparisons to the verifier's actual requests

Each opening address has both the public data for the corresponding
stage and the checked terminal equations on the very same page.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementAudit

open HayateStatementWords (Key)
open HayateStatementReader (rotation switching)
open HayateStatementEvidence (Initial Final primary switched)
open HayateOpeningPage (reached previous enough at_opening)
open HayateParameterLog (Parameters)
open HayateLocations (Version)
open HayatePublicClaim (normal)
open HayateArchive (Book cache tapes)
open HayateLeafPages (Equations)
open HayateClaimBinding (Binding)
open HayateLeafCheck (inspected)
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
set_option maxHeartbeats 1900000
set_option maxRecDepth 22500

section
variable {P X Y : Type} {k r d g n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g 17 n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}

variable {m : ℕ} (rule : Binding s f) (x : s.Source) (p : P) (c : Claim k)
    (rdr : Book m) (domain : 34 ≤ m) (off : ℕ) (ver : Version)
    (small : k ≤ 1024) (key : Key) (params : Parameters) (e : ℕ)

theorem first
    (ok : inspected HayateLookupRequests.main true
      (rule.restrict (HayateLoggedReader.main small params e (rotation ver k small key)))
      x p (normal ver c) rdr domain off) :
    ∃ z, reached v rdr domain off z ∧
      Initial ver small key c z params e (cache rdr) (previous v rdr domain off) ∧
      Equations HayateLookupRequests.main true (v p) (tapes rdr domain off (bill v)) z := by
  obtain ⟨z,h,t,leaf⟩ := at_opening _ _ _ _ _ _ _ _ _ _ ok
  have len := enough rdr domain off v
  exact ⟨z,h,primary ver small key c z params e _ _ (by omega) t,leaf⟩

end

section
variable {P X Y : Type} {k r d g n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g 12 n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}

variable {m : ℕ} (rule : Binding s f) (x : s.Source) (p : P) (c : Claim k)
    (rdr : Book m) (domain : 34 ≤ m) (off : ℕ) (ver : Version)
    (small : k ≤ 1024) (key : Key) (params : Parameters) (e : ℕ)

theorem second
    (ok : inspected HayateLookupRequests.key false
      (rule.restrict (HayateLoggedReader.key small ver params e (switching ver k small key)))
      x p (normal ver c) rdr domain off) :
    ∃ z, reached v rdr domain off z ∧
      Final ver small key c z params e (cache rdr) (previous v rdr domain off) ∧
      Equations HayateLookupRequests.key false (v p) (tapes rdr domain off (bill v)) z := by
  obtain ⟨z,h,t,leaf⟩ := at_opening _ _ _ _ _ _ _ _ _ _ ok
  have len := enough rdr domain off v
  exact ⟨z,h,switched ver small key c z params e _ _ (by omega) t,leaf⟩

end

end
end FormalProof4FHE.HasteBoots.HayateStatementAudit
