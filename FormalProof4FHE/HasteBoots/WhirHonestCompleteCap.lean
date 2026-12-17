module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteResponse

@[expose] public section
/-! Combine the actual collector and lookup prelude with a successful bounded verifier response. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteCap
open InputIndexedOracle NativeTranscript
open WhirHonestAdaptivePlan (cost value charge result)
open WhirHonestParentReplay (respond)
open WhirHonestParentPrice (bound)
open WhirHonestParentRegistry (Entry data)
open WhirHonestParentSubmission (read)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestParentChecked (initial finish verify accepted)
open WhirHonestStreamPrice (cap)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (fuel : ℕ)
    (s : Request) (w : World) (a : Parent) (p : Wire r.k) (o : Output r.k) (e : Entry r)

theorem checked (boot : value (initial r fuel s) w = some (a,p))
    (source : read r parse a = some e) (claim : e.request.claim = s.table.design.claim)
    (ok : let _ := r.nz
          value (respond r.pow18 r.d (data e) bound fuel a p) w = some (a,p,o))
    (le : let _ := r.nz
          cost (initial r fuel s) w + cost (respond r.pow18 r.d (data e) bound fuel a p) w ≤ cap) :
    accepted r parse fuel s w := by
  let _ := r.nz
  have eq : finish r parse fuel s (some (a,p)) =
      respond r.pow18 r.d (data e) bound fuel a p := by
    rw [finish,source]
    exact ite_eq_left claim
  refine ⟨(a,p,o),?_⟩
  rw [WhirPrefixCongruence.done]
  change cost (verify r parse fuel s) w ≤ cap ∧ value (verify r parse fuel s) w = some _
  rw [verify,charge,result,boot,eq]
  exact ⟨le,ok⟩

theorem direct (source : read r parse a = some e)
    (ok : let _ := r.nz
          value (respond r.pow18 r.d (data e) bound fuel a p) w = some (a,p,o))
    (le : let _ := r.nz
          cost (respond r.pow18 r.d (data e) bound fuel a p) w ≤ 2^46) :
    WhirHonestParentSubmission.accept r parse fuel (e.request.claim,a,p) w := by
  refine ⟨⟨e,source,rfl⟩,⟨(a,p,o),?_⟩⟩
  rw [WhirPrefixCongruence.done]
  simp only [WhirHonestParentGame.verify,source]
  exact ⟨le,ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteCap
