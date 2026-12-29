module
public import FormalProof4FHE.HasteBoots.HayateSupport
public import VCVio.Quantum.Oracle.Compressed.Equivalence
public import VCVio.Quantum.Oracle.Compressed.CellRead

@[expose] public section
/-!
# Purifying the uniform hash function

A family of private states indexed by the hash table is mapped
into a joint state with a compressed database. This map preserves
the average squared mass. A family independent of the hash table
starts with an empty database.
-/
namespace FormalProof4FHE.HasteBoots.HayatePurification

open NativeRootMessage (Digest)
open HayateSide (Memory)
open HayateWave (Wave mass)
open HayateAverage (mean)
open HayateChallenge (extension linear permute)
open Matrix Quantum Finset
open scoped Matrix.Norms.L2Operator Kronecker Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

abbrev Hash (X : Type) := X → Digest

variable {X V : Type} [Fintype X] [DecidableEq X]

def factor (X : Type) [Fintype X] : ℂ := cellAmp Digest ^ Fintype.card X

def embed (X : Type) [Fintype X] [DecidableEq X] : Matrix (Memory X) (Hash X) ℂ :=
  compressAll X Digest * basisMatrix (Database.ofFun : Hash X → Memory X)

theorem scale : ‖factor X‖^2 = (Fintype.card (Hash X) : ℝ)⁻¹ := by
  rw [factor,norm_pow,← pow_mul,mul_comm,pow_mul,norm_cellAmp_sq,
    inv_pow,show Fintype.card (Hash X) = _ from Fintype.card_fun,Nat.cast_pow]

theorem isometry : (embed X)ᴴ * embed X = 1 :=
  conjTranspose_compressAll_mul_basisMatrix_mul_self

theorem total (v : Wave (Hash X)) :
    mass (embed X *ᵥ (fun h => factor X * v h)) = mean (fun h => ‖v h‖^2) := by
  rw [mass,Matrix.sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self isometry]
  simp only [norm_mul,mul_pow,scale,← mul_sum,mean,div_eq_mul_inv]
  rw [mul_comm]

def wrap (v : Hash X → Wave V) : Wave (V × Memory X) := fun z =>
  (embed X *ᵥ (fun h => factor X * v h z.1)) z.2

theorem row (v : Hash X → Wave V) (x : V) :
    mass (fun d => wrap v (x,d)) = mean (fun h => ‖v h x‖^2) := total (fun h => v h x)

theorem empty (u : Wave V) (z : V × Memory X) :
    wrap (fun _ => u) z = if z.2 = Database.empty then u z.1 else 0 := by
  have eq : embed X * uniformColumn X Digest =
      basisMatrix (fun _ : Unit => (Database.empty : Memory X)) := by
    rw [embed,Matrix.mul_assoc,basisMatrix_ofFun_mul_uniformColumn,← Matrix.mul_assoc,compressAll_mul_self,
      Matrix.one_mul]
  have cell := Matrix.ext_iff.mpr eq z.2 ()
  simp only [Matrix.mul_apply,uniformColumn_apply,basisMatrix_apply] at cell
  change ∑ h, embed X z.2 h * (factor X * u z.1) = _
  simp only [factor,← mul_assoc,← sum_mul,cell,ite_mul,one_mul,zero_mul]

variable [Fintype V]

theorem mass_eq (v : Hash X → Wave V) :
    mass (wrap v) = mean (fun h => mass (v h)) := by
  unfold mass
  rw [Fintype.sum_prod_type,← HayateAverage.sum_mean (fun x h => ‖v h x‖^2)]
  exact sum_congr rfl (fun x _ => row v x)

theorem constant (u : Wave V) : mass (wrap (X := X) (fun _ => u)) = mass u := by
  rw [mass_eq,HayateAverage.const]

theorem permutation (e : Equiv.Perm V) (v : Hash X → Wave V) :
    (extension (permute e)).apply (wrap v) = wrap (fun h => (permute e).apply (v h)) := rfl

theorem operator [DecidableEq V] (A : Matrix V V ℂ) (small : ‖A‖ ≤ 1) (v : Hash X → Wave V) :
    (extension (linear A small)).apply (wrap v) = wrap (fun h => A *ᵥ v h) := by
  funext z
  change (∑ x, A z.1 x * (∑ h, embed X z.2 h * (factor X * v h x))) =
    ∑ h, embed X z.2 h * (factor X * ∑ x, A z.1 x * v h x)
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end FormalProof4FHE.HasteBoots.HayatePurification
