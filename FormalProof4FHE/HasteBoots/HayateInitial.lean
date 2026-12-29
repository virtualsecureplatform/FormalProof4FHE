module
public import FormalProof4FHE.HasteBoots.HayateTables
public import FormalProof4FHE.HasteBoots.HayateMultiproof

@[expose] public section
/-!
# Initial authenticated WHIR words

The word is defined from the public roots and their earlier caches.
The acceptance test checks the later descriptors and multiproofs. A
read mixes the submitted values at the requested position directly.
Switching uses consecutive powers in table order, starting at zero.
-/
namespace FormalProof4FHE.HasteBoots.HayateInitial

open HayateGoldSix (K)
open HayateTables (Layout)
open HayateBlocks (Access)
open HayateBase (up)
open HayateFront (expand)
open HayateBundles (Matrix)
open WhirAgreement (mix)
open WhirMultiProof (Cache Descriptor baseValue)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

structure Source (lift : Bool) (b r : ℕ) where
  positive : 0 < b
  count : ℕ
  layout : Layout count
  mode : layout.lift = lift
  size : layout.size = r
  old : Fin count → Cache

namespace Source

variable {lift : Bool} {b r : ℕ} (s : Source lift b r)

def rows : Matrix (2^b) r := fun i => s.layout.frozen s.old b (i.cast s.size.symm)

def loss := s.layout.loss s.old b

theorem stable (final : Cache) (safe : ¬ s.loss final)
    (le : ∀ i, WhirCacheAgreement.Extends (s.old i) final) :
    s.rows = ({ s with old := fun _ => final } : Source lift b r).rows := by
  unfold rows
  rw [s.layout.unchanged s.old b final safe le]

theorem overBase {d : ℕ} {agr : ℚ} (p : HayateFold.Params b 0 d agr) :
    HayateBase.overBase (HayateBundles.Code.fromParams p) s.rows := by
  unfold rows Layout.frozen
  split
  · next ok =>
      exact HayateBase.initial p (fun i => HayateBlocks.source _ _
        (s.layout.flatten _ ok 0 (fun _ => []) s.old) b (i.cast s.size.symm))
  · have h := HayateBase.initial (r := r) p (fun _ _ => 0)
    exact ⟨h.1, fun _ _ => map_zero _⟩

structure Proof where
  desc : Fin s.count → Descriptor
  valid : s.layout.Good desc
  values : s.layout.Values
  paths : s.layout.Paths desc

namespace Proof
variable {s} (u : s.Proof)

def check := s.layout.Verified u.desc u.valid u.values u.paths s.old b

def valuesAt (j : ℕ) (i : Fin r) :=
  let h := s.layout.unpackRow (i.cast s.size.symm)
  up (baseValue (u.values h.1 j h.2))

theorem read {final : Cache} {indices : List ℕ} (ok : u.check final indices)
    (safe : ¬ s.loss final) (i : Fin r) (j : Fin (2^b)) (asked : j.val ∈ indices) :
    s.rows i j = u.valuesAt j.val i :=
  s.layout.all_read _ _ _ _ _ _ _ _ ok safe s.positive _ _ asked

def linear (coeff : Fin r → K) : Access b 0 where
  frozen := expand (mix s.rows coeff)
  opened j _ := ∑ i, coeff i * u.valuesAt j i
  check := u.check
  loss := s.loss
  agree final indices ok safe j hj := by
    funext lane
    simp only [expand,HayateBlocks.singleton,mix,LinearMap.coe_mk,AddHom.coe_mk,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,u.read ok safe _ j hj]

def switching {t : Source false b (r+1)} (v : t.Proof) (eta : K) : Access b 0 where
  frozen := expand (WhirEtaAgreement.batch t.rows eta)
  opened j _ := ∑ i, eta^(i : Fin (r+1)).val * v.valuesAt j i
  check := v.check
  loss := t.loss
  agree final indices ok safe j hj := by
    funext lane
    simp only [expand,HayateBlocks.singleton,WhirEtaAgreement.batch,WhirAuxLinear.combine,
      v.read ok safe _ j hj]

theorem table {t : Source false b r} (v : t.Proof) (j : ℕ) (i : Fin r) :
    let eq := (t.layout.switch_size t.mode).symm.trans t.size
    let k := i.cast eq.symm
    v.valuesAt j i = up (baseValue (v.values k j ⟨0,by rw [t.layout.single t.mode]; decide⟩)) := by
  let eq := (t.layout.switch_size t.mode).symm.trans t.size
  let k := i.cast eq.symm
  have first : (t.layout.unpackRow (i.cast t.size.symm)).1 = k :=
    t.layout.switch_index t.mode k
  have get (x : Σ i, Fin (t.layout.rows i)) (e : x.1 = k) :
      v.values x.1 j x.2 = v.values k j ⟨0,by rw [t.layout.single t.mode]; decide⟩ := by
    obtain ⟨l,y⟩ := x
    change l = k at e
    subst l
    exact congrArg _ (Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      (by simpa only [t.layout.single t.mode] using y.isLt : y.val < 1))))
  exact congrArg (fun x => up (baseValue x)) (get _ first)

end Proof
end Source
end
end FormalProof4FHE.HasteBoots.HayateInitial
