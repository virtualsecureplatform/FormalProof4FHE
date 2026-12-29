module
public import FormalProof4FHE.HasteBoots.HayateClaimCheck
public import FormalProof4FHE.HasteBoots.HayateNativeViews

@[expose] public section
/-!
# The verified claim supplies all the pages for lookup realization
-/
namespace FormalProof4FHE.HasteBoots.HayateViewCheck

open HayateArchive (Book cache tapes)
open HayateClaimCheck (inspected)
open HayateClaimBinding (Binding)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents)
open HayateViewPages (Pages)
open HayateExecution (bill)
open scoped Classical
noncomputable section

variable {P X Y : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}

variable {m : ℕ} (rule : Binding s f) (x : s.Source) (p : P) (claim : Claim k)
    (rdr : Book m) (domain : 34 ≤ m) (off : ℕ)

theorem pages (ok : inspected rule x p claim rdr domain off) :
    Pages rule x p claim (cache rdr) (tapes rdr domain off (bill v)) := by
  refine ⟨by rw [tapes,List.length_ofFn],?_⟩
  intro i
  obtain ⟨z,_,present,parsed⟩ := ok.2.2.2.2 i
  exact ⟨z,present,parsed⟩

end
end FormalProof4FHE.HasteBoots.HayateViewCheck
