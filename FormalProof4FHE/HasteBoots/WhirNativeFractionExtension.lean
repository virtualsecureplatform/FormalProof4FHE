module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionQuadReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExtension
open NativeFields (Goldilocks)
open WhirGoldFour (K basis)
open WhirPulled (lift)
open WhirCosetEvaluation (value domain addr)
open WhirMultiProof (Quartic ext)
open WhirMainInner (generator)
open WhirClaimWords (encode)
open WhirHonestCompleteResponse (config)
open WhirLogSelection (Case)
open WhirConcreteV13Profile (aux)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
noncomputable section

def lane (a : ℕ → K) (l : Fin 4) (i : ℕ) := basis.equivFun (a i) l

theorem project (d : ℕ) (a : ℕ → K) (z : Goldilocks) (l : Fin 4) :
    basis.equivFun (value d a (lift z)) l = value d (lane a l) z := by
  unfold value WhirSharedSumcheck.dot
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← WhirHonestNativeSymbols.weights,mul_comm]
  change basis.equivFun (algebraMap Goldilocks K _ * a i) l = _
  rw [← Algebra.smul_def,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem square (n : ℕ) (lt : n < 32) :
    generator (n+1) * generator (n+1) = generator n := by
  unfold generator
  rw [← map_mul,show 32-n = 32-(n+1)+1 by omega,WhirDomain.shrink,sq]

variable (c : Case) (ref : WhirForkPath.Public c.n c.m c.k)
local notation "A" => config c ref

theorem generators : (A).second.w = generator 16 ∧
    (A).third.w = generator 15 ∧ (A).last.w = generator 14 := by
  have h : (A).first.w = generator 17 := rfl
  have u : (A).second.w = (A).first.w * (A).first.w := rfl
  have v : (A).third.w = (A).second.w * (A).second.w := rfl
  have z : (A).last.w = (A).third.w * (A).third.w := rfl
  rw [h,square 16 (by decide)] at u
  rw [u,square 15 (by decide)] at v
  rw [v,square 14 (by decide)] at z
  exact ⟨u,v,z⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExtension
