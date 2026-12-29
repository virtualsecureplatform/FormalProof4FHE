module
public import FormalProof4FHE.HasteBoots.HayateZero
public import FormalProof4FHE.HasteBoots.WhirEtaBase

@[expose] public section
/-!
# Descent of every source candidate to the base field

The committed words and initial evaluation points are over Goldilocks.
Enough common positions fix every polynomial under Frobenius. The
Boolean-row decoder therefore produces genuine base-field entries for
all physical rows, including rows used in multiple opening stages.
No restriction on a prover's OOD replies is needed for this step.
-/
namespace FormalProof4FHE.HasteBoots.HayateBase

open NativeFields (Goldilocks goldilocksModulus)
open HayateGoldSix (K)
open HayateBundles (Tuple Matrix Code)
open HayateSparse (Trace)
open WhirEtaBase (fixed_coeff fixed_decode)
open WhirBatchFold (Bank)
open Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

abbrev up := algebraMap Goldilocks K
def phi := frobenius K goldilocksModulus

theorem base_fixed (a : Goldilocks) : phi (up a) = up a := by
  change (up a)^goldilocksModulus = _
  rw [← map_pow,ZMod.pow_card]

theorem down (z : K) (fixed : phi z = z) : ∃ a : Goldilocks, up a = z := by
  have base := (Subfield.mem_bot_iff_pow_eq_self K goldilocksModulus (x := z)).mpr fixed
  exact (show (⊥ : Subfield K) ≤ up.fieldRange from bot_le) base

def read (z : K) : Goldilocks := if h : phi z = z then (down z h).choose else 0

theorem cast_read {z : K} (fixed : phi z = z) : up (read z) = z := by
  rw [read,dite_eq_left fixed]
  exact (down z fixed).choose_spec

theorem read_cast (a : Goldilocks) : read (up a) = a :=
  up.injective (cast_read (base_fixed a))

variable {n r d b k : ℕ} {agr : ℚ}

def rows (d : ℕ) (u : Tuple r) : Bank Goldilocks r :=
  fun i l => read (Trace.rows (d := d) u i l)

def overBase (a : Code n d) (ys : Matrix n r) :=
  (∀ j, phi (a.xs j) = a.xs j) ∧ ∀ i j, phi (ys i j) = ys i j

theorem coefficients {a : Code n d} {ys : Matrix n r} (native : overBase a ys)
    {u : Tuple r} (hu : u ∈ a.list ys) (i : Fin r) :
    ∀ j, phi ((u i).coeff j) = (u i).coeff j := by
  obtain ⟨deg,s,sz,same⟩ := (a.mem _ _).mp hu
  have bound : 2^d ≤ a.threshold := (WhirClassicalRounds.numeric a.check.cert).1.1
  have pos : 0 < 2^d := by positivity
  exact fixed_coeff a.xs (ys i) a.inj s (D := 2^d-1) (by omega)
    (u i) (by have := deg i; omega) (fun j hj => same j hj i) phi native.1 (native.2 i)

theorem recover {a : Code n d} {ys : Matrix n r} (native : overBase a ys)
    {u : Tuple r} (hu : u ∈ a.list ys) (i : Fin r) (l : ℕ) :
    up (rows d u i l) = Trace.rows (d := d) u i l :=
  cast_read (fixed_decode phi d _ (coefficients native hu i) l)

theorem initial (p : HayateFold.Params b k d agr) (v : Fin r → Fin (2^(b+k)) → Goldilocks) :
    overBase (Code.fromParams p) (fun i j => up (v i j)) := by
  constructor
  · intro j
    simp only [Code.fromParams,WhirCosetEvaluation.domain,HayateProfiles.root,map_pow]
    rw [base_fixed]
  · exact fun _ _ => base_fixed _

theorem pq128 (prof : Protocol16VirtualAndQromSecurity.Protocol16BlowupProfile)
    (main : Fin r → Fin (HayatePcs.mainSize prof) → Goldilocks)
    (key : Fin n → Fin (HayateKey.size prof) → Goldilocks) :
    overBase (HayatePcs.mainCode prof) (fun i j => up (main i j)) ∧
    overBase (HayateKey.code prof) (fun i j => up (key i j)) :=
  ⟨initial (HayatePcs.params prof) main,initial (HayateKey.params prof) key⟩

end
end FormalProof4FHE.HasteBoots.HayateBase
