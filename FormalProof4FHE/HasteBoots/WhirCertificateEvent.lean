module
public import FormalProof4FHE.HasteBoots.WhirCaseUnion

@[expose] public section
/-! Recovering a certificate is also necessary on every accepting path.
Thus the joint residual event identifies exactly the worlds where some
choice of wrapper fails to certify. -/
namespace FormalProof4FHE.HasteBoots.WhirCertificateEvent
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case)
open WhirForcedLifetime (missed uncertified joint price)
open WhirSharedMachine (shared)
open OracleProgram (run)
open scoped Classical
noncomputable section

theorem certified (c : Case) (w : World) :
    c.Certified w ↔ w ∉ c.missed := by
  refine ⟨fun good bad => ?_,c.valid w⟩
  let _ := c.nz
  obtain ⟨accept,no⟩ := bad
  obtain ⟨⟨a,p,o⟩,yes⟩ := Option.ne_none_iff_exists'.mp accept
  by_cases h : c.joint = true
  · simp only [Case.Certified,Case.missing,ite_eq_left h] at good no
    obtain ⟨data,eq,_⟩ := good a p o yes
    exact (Option.some_ne_none data) (eq.symm.trans no)
  · simp only [Case.Certified,Case.missing,ite_eq_right h] at good no
    obtain ⟨data,eq,_⟩ := good a p o yes
    exact (Option.some_ne_none data) (eq.symm.trans no)

theorem wrappers (c : Case) (w : World) :
    (∃ b, ¬ (c.withMode b).Certified w) ↔ w ∈ WhirCompactSelection.event c := by
  simp only [certified,not_not]
  exact ⟨fun ⟨b,h⟩ => WhirCompactSelection.both c b h,fun h => ⟨true,h⟩⟩

variable {S : Type} (step : S → OracleMachine.Command S Case) (start : S)

theorem exact_event : uncertified step start = missed step start := by
  ext w
  simp only [uncertified,missed,Set.mem_ofPred_eq,wrappers]

theorem exact_lifetime :
    law (uncertified step start) = ∫⁻ w, price step start joint w ∂law := by
  rw [exact_event,WhirForcedLifetime.exact_joint]

end
end FormalProof4FHE.HasteBoots.WhirCertificateEvent
