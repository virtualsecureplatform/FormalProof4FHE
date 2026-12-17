module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteBody

@[expose] public section
/-! Reinsert multiplicities from the selected case and run the actual profile and fuel checks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteBoot
open InputIndexedOracle NativeTranscript
open WhirHonestAdaptivePlan (value cost result charge)
open WhirForkExecution (Check next)
open WhirForkVerifier (Wire)
open WhirAuxFork (Parent)
open WhirMultiplicity (Lookup Body)
open WhirHonestCompleteBody (body)
open WhirHonestStreamProfile (profile)
open WhirHonestStreamDesign (Request prepare)
open WhirHonestParentChecked (initial staged)
open WhirHonestParentCase (decode)
open WhirHonestParentChoice (boot)
open WhirHonestStreamEightyGame (rows)
open WhirHonestAdaptiveWire (wire)
open WhirFixedAssignment (Fixed compiled)
open WhirLogSelection (Case)
open WhirHonestCompiled (spec)
open WhirLookupRegistration (before)
noncomputable section

variable {n m k : ℕ}

theorem assemble (l : Parent → Lookup n m k) (pre : Check (Parent × Body k))
    (a : Parent) (f : Wire k) (w : World) (same : f.mult = (l a).claims)
    (run : value pre w = some (a,body f)) :
    value (WhirMultiplicity.prepare l pre) w = some (a,f) ∧
    cost (WhirMultiplicity.prepare l pre) w = cost pre w := by
  simp only [WhirMultiplicity.prepare,next,result,charge,run]
  rw [← same]
  exact ⟨rfl,Nat.add_zero _⟩

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)

abbrev prelude := before c.d c.fuel c.attempts c.br c.ks (wire c hl hr).mode

theorem start (a : Parent) (f : Wire c.k) (w : World) (same : f.mult = (spec c a).claims)
    (run : value (prelude c hl hr) w = some (a,body f)) :
    let _ := c.nz
    value (boot c.d (wire c hl hr)) w = some (a,f) ∧
    cost (boot c.d (wire c hl hr)) w = cost (prelude c hl hr) w :=
  assemble (spec c) (prelude c hl hr) a f w same run

theorem initialRun (r : Request) (w : World) (u : Fixed) (small : rows r.table)
    (found : value (prepare r) w = some u) (eq : staged (compiled u) = c)
    (a : Parent) (f : Wire c.k) (same : f.mult = (spec c a).claims)
    (run : value (prelude c hl hr) w = some (a,body f)) :
    value (initial (profile c) c.fuel r) w = some (a,f) ∧
    cost (initial (profile c) c.fuel r) w = cost (prepare r) w + cost (prelude c hl hr) w := by
  let _ := c.nz
  have hit : decode (profile c) c = some (wire c hl hr) := by
    simp [decode,hl,hr]
    rfl
  have step := start c hl hr a f w same run
  have fuel : (wire c hl hr).fuel = c.fuel := rfl
  simp only [initial,ite_eq_left small,next,result,charge,found,eq,hit,ite_eq_left fuel]
  exact ⟨step.1,congrArg (_ + ·) step.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteBoot
