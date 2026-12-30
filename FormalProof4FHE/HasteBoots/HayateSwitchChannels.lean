module
public import FormalProof4FHE.HasteBoots.HayateSwitchOrder
public import FormalProof4FHE.HasteBoots.HayateSwitchRoots

@[expose] public section
/-! Every challenge request made by the projected verifier fits the common
response space. Coefficients are sampled only for the deduplicated indices. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

open HayateTape HayateFiatShamir WhirNoPowQueries HayateGoldSix
open NativeAtomicIndexLaw NativeIndexRequest

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields

/-- 1536 consecutive little-endian candidates, or 12288 bytes per XOF input. -/
abbrev Response := RawNoPow 1536

theorem room : ∀ i, let s := stage i
    s.draws ≤ 1536 ∧ 32 * (s.samples * s.K.log2 * 6) + 320 ≤ 31 * 1536 ∧
    32 * ((s.samples + s.draws + 1) * 6) + 320 ≤ 31 * 1536 := by decide +kernel

def drawSampler (t n b : ℕ) (num : t ≤ 1536) (eq : n = 2^b) (bits : b ≤ 64) :
    Sampler Response (Fin t → Fin n) :=
  eq.symm ▸ indexSampler num bits

theorem drawSampler_val (t n b : ℕ) (num : t ≤ 1536) (eq : n = 2^b) (bits : b ≤ 64)
    (raw : Response) :
    (drawSampler t n b num eq bits).read raw =
      some (fun j => Fin.cast eq.symm
        (typedDraws b t (HayateQuantumFold.firstBytes num raw) j)) := by
  subst n
  rfl

variable (g : Fin 6 → Goldilocks) (a : Setup)


theorem picks_card {I : Type} {t : ℕ} (ids : Fin t → I) : (picks ids).card ≤ t :=
  card_image_le.trans (by rw [card_univ,Fintype.card_fin])

def channel (i : Fin 6) : Channel Response (plan (E := K) g a i) where
  points := fieldSampler (room i).2.1 (pointLayout _ _)
  ids := drawSampler _ _ _ (room i).1 (powers i).1 (by have := (powers i).2; omega)
  coeff ids := fieldSampler (e := coeffLayout _ (picks ids)) (by
    have few : (picks ids).card ≤ (stage i).draws :=
      picks_card ids
    have := (room i).2.2
    change 32 * (((stage i).samples + (picks ids).card + 1) * 6) + 320 ≤ 31 * 1536
    omega)

def switchSource : Source Response (switching (E := K) g a) where
  coin := fieldSampler (by decide) single
  head := fieldSampler (by simp only [plan]; decide +kernel) (Equiv.refl _)
  short := by simp only [plan]; decide +kernel
  steps := (channel g a 0,channel g a 1)

def rotateSource : Source Response (rotation (E := K) g a) where
  coin := fieldSampler (by decide) single
  head := fieldSampler (by simp only [plan]; decide +kernel) (Equiv.refl _)
  short := by simp only [plan]; decide +kernel
  steps := (channel g a 2,channel g a 3,channel g a 4,channel g a 5)

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
