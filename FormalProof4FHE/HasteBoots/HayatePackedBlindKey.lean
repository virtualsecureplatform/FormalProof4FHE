module
public import FormalProof4FHE.HasteBoots.HayatePackedPublic
public import FormalProof4FHE.HasteBoots.HayatePackedFactors
public import FormalProof4FHE.HasteBoots.HayateMainMap

@[expose] public section
/-!
# The sixteen public rotation-key tables

The first eight components contain the first gadget and the next
eight the second gadget. Each table is in the NTT domain, with
three stored blocks per ciphertext half. Rows 728 through 767
are physically present and carry zero.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedBlindKey

open HayateRadix (F)
open HayateAffine (literal variableAt)
open HayatePackedSource (replace)
open HayatePackedPublic (main)
open HayateLocations (Version count side publicKey inner)
open HayateProjection (halves)
open HayateGate (Round Padded)
open HayateTransform (Control Index ntt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

abbrev Key := Round → Control

def offset : Fin 16 × Bool × Fin 3 ≃ Fin 96 :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr finTwoEquiv.symm
    (Equiv.refl _)).trans finProdFinEquiv)).trans finProdFinEquiv

theorem offset_val (h : Fin 16) (b : Bool) (a : Fin 3) :
    (offset (h,b,a)).val = 6*h.val + 3*side b + a.val := by
  change a.val + 3*(finTwoEquiv.symm b).val + 6*h.val = _
  rw [show (finTwoEquiv.symm b).val = side b by cases b <;> rfl]
  omega

theorem slot (v : Version) (k : ℕ) (h : Fin 16) (b : Bool) (a : Fin 3) :
    (main v k).slot (offset (h,b,a)) = publicKey v b k (halves.symm h).1 (halves.symm h).2 a := by
  rw [← HayatePackedPublic.main_slot]
  apply congrArg
  apply Fin.ext
  rw [offset_val]
  obtain ⟨⟨c,d⟩,rfl⟩ := halves.surjective h
  simp only [Equiv.symm_apply_apply]
  cases c
  · rw [(HayateProjection.halves_order d).1]
    simp [side]
  rw [(HayateProjection.halves_order d).2]
  simp [side]

def words (bk : Key) (r : Fin 96) (l : ℕ) : F :=
  let (h,b,a) := offset.symm r
  let j := 256*a.val + l/1024
  if hj : j < 728 then
    ntt (bk ⟨j,hj⟩ (halves.symm h).1 (halves.symm h).2 b) ⟨l%1024,by omega⟩
  else 0

def pub (v : Version) (k : ℕ) (bk : Key) := (main v k).assign (words bk)

def part (j : Padded) (hj : j.val < 768) : Fin 3 := ⟨j.val / 256,by omega⟩

variable (bk : Key) (h : Fin 16) (b : Bool) (j : Padded) (hj : j.val < 768) (i : Index)

theorem read :
    words bk (offset (h,b,part j hj)) (inner j i).val =
      if ha : j.val < 728 then
        ntt (bk ⟨j.val,ha⟩ (halves.symm h).1 (halves.symm h).2 b) i
      else 0 := by
  have round : 256*(part j hj).val+(inner j i).val/1024 = j.val := by
    simp only [part,HayateLocations.inner]
    omega
  have eq : (⟨(inner j i).val%1024,by omega⟩ : Index) = i := Fin.ext (by
    simp only [HayateLocations.inner]
    omega)
  simp only [words,Equiv.symm_apply_apply,round,eq]

theorem fixed (v : Version) (k : ℕ) :
    replace (pub v k bk) (variableAt
      (publicKey v b k (halves.symm h).1 (halves.symm h).2 (part j hj)) (inner j i)) =
      literal (if ha : j.val < 728 then
        ntt (bk ⟨j.val,ha⟩ (halves.symm h).1 (halves.symm h).2 b) i else 0) := by
  rw [← slot,← read bk h b j hj i]
  exact (main v k).fixed _ _ _

end
end FormalProof4FHE.HasteBoots.HayatePackedBlindKey
