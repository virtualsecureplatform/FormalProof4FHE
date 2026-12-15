module
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryWriter

@[expose] public section
/-! Conditional completeness for a matched package installed at its
auxiliary digest. The original registry need not contain that package. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegistryComplete
open InputIndexedOracle
open WhirGoldFour (K)
open WhirFixedAssignment (Fixed assignment compiled)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout standalone)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRegistryPlacement (Within selected)
open WhirHonestRegistryReplay (key updated)
open WhirHonestCompiledWriter (commitments install Valid)
open WhirHonestCompiledPackage (parent)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestStageRegistry (entry)
open WhirHonestMatchedSampling (Matched)
open WhirHonestCheckedRoutes (test)
open WhirHonestLocalReader (Pair)
open WhirHonestPackageSampler (left right)
open WhirHonestRegistryWriter (Sources valid_iff)
open WhirHonestRecipeSelection (FirstOnly early)
open WhirHonestHeader (complete draws)
open WhirHonestChain (Nonces)
open WhirHonestParent (Clean)
open WhirHonestCompiledFields (br ks)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (w : World) (x : InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k) (y : InputPlan u)
    (pos : 0 < u.base.attempts) (route : test u.base = true)
    (src : Sources u x) (result : u.claim.output = WhirPbsRelation.result u.claim)
    (pair : Pair u (entry u.base.d u.base.fuel u.aux w y))
include pos route src result pair

theorem valid (first : FirstOnly l) (sep : Separate l) (ok : Matched aux l u x fields w y)
    (room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w y)) :
    let pkg := entry u.base.d u.base.fuel u.aux w y
    let f := updated aux l u w pkg room
    let h := fields (commitments u y w aux l)
    WhirHonestBaseCircuit.Template (assignment f) (parent f y w aux l h.header) →
    ∃ r s, Valid f y w aux l h r s := by
  intro pkg f h template
  have eq := selected u _ pkg room (parent f y w aux l h.header)
    (WhirHonestRegistryReplay.selected aux l u w pkg room y first h.header)
  exact (valid_iff u x aux l w fields y sep pos route src ok room eq).mpr
    ⟨template,result,pair⟩

variable (v : ℕ → K) (ns : Nonces)

theorem grouped (first : FirstOnly l) (sep : Separate l) (ok : Matched aux l u x fields w y)
    (room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w y)) :
    let pkg := entry u.base.d u.base.fuel u.aux w y
    let f := updated aux l u w pkg room
    let h := fields (commitments u y w aux l)
    WhirHonestBaseCircuit.Template (assignment f) (parent f y w aux l h.header) →
    (complete aux l w (compiled (install f y w aux l h)) h.header f.aux
      (br f (left y)) (ks f (right y)) v ns ↔
      draws aux l w (compiled f) h.header f.aux (br f (left y)) (ks f (right y)) v ns ∧
      Clean aux l w (compiled f) f.aux (br f (left y)) (ks f (right y))) := by
  intro pkg f h template
  obtain ⟨r,s,verified⟩ := valid aux l u w x fields y pos route src result pair first sep ok room template
  exact WhirHonestCompiledWriter.grouped f y w aux l h r s v ns (early first) verified

theorem single (ok : Matched aux standalone u x fields w y)
    (room : Within u (key aux standalone u w) (entry u.base.d u.base.fuel u.aux w y)) :
    let pkg := entry u.base.d u.base.fuel u.aux w y
    let f := updated aux standalone u w pkg room
    let h := fields (commitments u y w aux standalone)
    WhirHonestBaseCircuit.Template (assignment f) (parent f y w aux standalone h.header) →
    (complete aux standalone w (compiled (install f y w aux standalone h)) h.header f.aux
      (br f (left y)) (ks f (right y)) v ns ↔
      draws aux standalone w (compiled f) h.header f.aux (br f (left y)) (ks f (right y)) v ns) := by
  intro pkg f h template
  obtain ⟨r,s,verified⟩ := valid aux standalone u w x fields y pos route src result pair
    WhirHonestRecipeSelection.single WhirHonestEarlyRoots.single ok room template
  exact WhirHonestCompiledWriter.single f y w aux h r s v ns verified

end
end FormalProof4FHE.HasteBoots.WhirHonestRegistryComplete
