module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCallSites

@[expose] public section
/-!
# Read the selected internal body and exact parameter count from prepared requests
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallees

open HayateRustSource (sourceBody siteHooks count traitImplementation)
open HayateRustUllbc (BasicBlock Invocation Target)
open HayateRustUllbcProjection (Hook)
open HayateRustMir (SiteRef)
open HayateRustUllbcCall (Function Request prepare resolve)
open HayateRustUllbcHeap (Heap)
open HayateRustUllbcTargets (index route declaration implementation)
open HayateRustUllbcAlignment (monitoring)
open HayateRustReturnValues (target)
open HayateRustUllbcCallSites (check body primary supported verified imported)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k u n decl : Nat} {bb : BasicBlock} {inv : Invocation} {fn : Target}
    {req : Request} {ref : SiteRef} {mem after : Heap}
variable {label : Hook} {m : Nat}
theorem at_call (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (e : bb.exit = .call inv j u) :
    supported i bb.number inv.func = true ∧
      route i bb.number inv.func = (primary (siteHooks i bb.number)).bind (body i) ∧
      ∀ k, route i bb.number inv.func = some k →
        inv.args.length = (sourceBody k).arity ∧ imported inv = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp verified.1 i (List.mem_range.mpr top)) bb hit
  simp only [check,e,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro k eq
  have test := h.2
  rw [eq] at test
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp test).1,(Bool.and_eq_true_iff.mp test).2⟩

theorem selected (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (e : bb.exit = .call inv j u) (args : prepare mem inv = some (req,after)) :
    implementation i bb.number req.func = some k ↔
    ∃ ref, primary (siteHooks i bb.number) = some ref ∧
      HayateRustReturnValues.target i ref = .body k := by
  rw [HayateRustUllbcTargets.resolved _ _ args,(at_call top hit e).2.1]
  simp only [Option.bind_eq_some_iff,body]
  exact exists_congr (fun r => and_congr_right fun _ => by
    cases HayateRustReturnValues.target i r <;> simp)

theorem arity (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (e : bb.exit = .call inv j u) (args : prepare mem inv = some (req,after))
    (entry : implementation i bb.number req.func = some k) :
    k < count ∧ declaration i bb.number inv.func = some (sourceBody k).decl ∧
      req.values.length = (sourceBody k).arity ∧
      ∃ f, HayateRustUllbcInput.call req.invocation = some (.external f) := by
  rw [HayateRustUllbcTargets.resolved _ _ args] at entry
  obtain ⟨lt,dest⟩ := HayateRustUllbcTargets.route_iff.mp entry
  obtain ⟨num,lib⟩ := (at_call top hit e).2.2 k entry
  obtain ⟨same,len,_⟩ := HayateRustUllbcCall.prepared args
  refine ⟨lt,dest,len.trans num,?_⟩
  rw [same]
  unfold imported at lib
  split at lib <;> first | contradiction | exact ⟨_,by assumption⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallees
