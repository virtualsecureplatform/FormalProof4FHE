import FormalProof4FHE.LWE.GSWOneCircularReorderEnergy

/-! # Reordering intact ciphertexts realizes the permuted-message endpoint -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView Direct.Complement

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (π : Equiv.Perm (Fin n)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

set_option backward.isDefEq.respectTransparency false

def permute (X : StoredView g n p) : StoredView g n p :=
  (X.1, Vector.ofFn fun i ↦ X.2.get (π i))

def col : Fin M → Fin M :=
  Fin.addCases (publicColumn g) fun j ↦
    controlColumn g (π (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2

omit [NeZero q] in
theorem col_inv (c : Fin M) :
    col g p π.symm (col g p π c) = c := by
  refine Fin.addCases (m := p) (n := n * ((n+1)*g.levels)) (fun i ↦ ?_) (fun k ↦ ?_) c
  · simp [col,publicColumn]
  obtain ⟨⟨v,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp [-finProdFinEquiv_symm_apply,col,controlColumn]

def shuffle (X : Raw) : Raw :=
  (fun i c ↦ X.1 i (col g p π c),fun c ↦ X.2 (col g p π c))

omit [NeZero q] in
theorem store (X : Raw) :
    permute g p π (storeTranscript g X) = storeTranscript g (shuffle g p π X) := by
  apply Prod.ext
  · simp [permute,storeTranscript,shuffle,publicColumn,col]
  apply Vector.ext
  intro i hi
  simp [-finProdFinEquiv_symm_apply,permute,storeTranscript,shuffle,controlColumn,col,Vector.get]

theorem stamp_permute (s : Bits n) :
    shuffle g p π (stamp g p s) = stamp g p (s ∘ π) := by
  have h (c : Fin M) :
      jointMessages g s (col g p π c) = jointMessages g (s ∘ π) c ∧
      (jointLayout g n p).coordinate (col g p π c) = (jointLayout g n p).coordinate c ∧
      (jointLayout g n p).weight (col g p π c) = (jointLayout g n p).weight c := by
    refine Fin.addCases (m := p) (n := n * ((n+1)*g.levels)) (fun i ↦ ?_) (fun k ↦ ?_) c
    · simp [col,publicColumn,jointMessages,jointLayout]
    obtain ⟨⟨v,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp [-finProdFinEquiv_symm_apply,col,controlColumn,jointMessages,jointLayout,selfKeyMessages,selfKeyPosition,
      selfKeyLayout,binaryEmbed]
  apply Prod.ext
  · ext i c
    simp only [shuffle,stamp,maskShift,(h c).1,(h c).2.1,(h c).2.2]
  · funext c
    simp only [shuffle,stamp,bodyShift,(h c).1,(h c).2.1,(h c).2.2]

def maskPerm : Equiv.Perm (Masks q n M) where
  toFun A i c := A i (col g p π c)
  invFun A i c := A i (col g p π.symm c)
  left_inv A := by ext i c; exact congrArg (A i) (col_inv g p π.symm c)
  right_inv A := by ext i c; simp [col_inv]

def errorPerm : Equiv.Perm (Fin M → ZMod q) where
  toFun e c := e (col g p π c)
  invFun e c := e (col g p π.symm c)
  left_inv e := by funext c; exact congrArg e (col_inv g p π.symm c)
  right_inv e := by funext c; simp [col_inv]

theorem iid :
    evalDist (errorPerm g p π <$> ProbComp.sampleIID M χ) = evalDist (ProbComp.sampleIID M χ) := by
  let P : Equiv.Perm (Fin M) := ⟨col g p π.symm,col g p π,
    col_inv g p π.symm,col_inv g p π⟩
  apply evalDist_ext
  intro e
  rw [probOutput_map_equiv]
  simp only [ProbComp.sampleIID, FiniteProduct.probOutput_fin_mOfFn]
  exact Equiv.prod_comp P (fun c ↦ Pr[= e c | χ])

theorem law (s : Bits n) :
    evalDist (Twin.fixed χ M s >>= mark g p (fun X ↦ D (permute g p π X)) s) =
      evalDist (Twin.fixed χ M s >>= mark g p D (s ∘ π)) := by
  have he (X : Raw) : permute g p π (storeTranscript g (X + stamp g p s)) =
      storeTranscript g (shuffle g p π X + stamp g p (s ∘ π)) := by
    rw [store, ← stamp_permute]
    rfl
  simp only [Twin.fixed,mark,liftObserver,bind_assoc,pure_bind,he]
  let P := maskPerm g p π
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross P P.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (iid χ g p π)
    (fun f ↦ mark g p D (s ∘ π) (P A, vecMul (binaryEmbed s) (P A) + f))
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hr
  exact hr

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder
