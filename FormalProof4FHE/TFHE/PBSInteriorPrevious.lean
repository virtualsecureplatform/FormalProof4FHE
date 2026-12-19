module
public import FormalProof4FHE.TFHE.PBSInteriorPhase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
open Merge (Frame Key representative)
variable (t : Twiddles) (z : Frame) (k : Key) (i : Bool) (d l : ℕ)
def band (s : Setup stock) (c : Cipher) :=
  Aggregate.close s d c i ∧ ¬Aggregate.close s l c i

theorem fixed (hd : 42 ≤ d) (hl : 42 ≤ l) (s : Setup stock) (c : Cipher)
    (h : band i d l s c) (j : Bool) :
    ¬ Within (readPhase s c).val (encodeWord j) (1/(l:ℝ)) := by
  intro he
  have hc : (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  have hq : Aggregate.close s l c j := (Native.close_congr hc).mp he
  have hi := decode_ok s c i (Radius.shrink (by decide : 0 < 42) hd h.1)
  have hj := decode_ok s c j (Radius.shrink (by decide : 0 < 42) hl hq)
  exact h.2 ((hj.symm.trans hi) ▸ hq)

theorem previous (hd : 42 ≤ d) (hl : 42 ≤ l)
    (h : band i d l (secret k.1) (Merge.result t k z)) :
    Precise.extreme (secret k.1) t (representative z.2) z.1 l k.2.1 k.2.2.2 := by
  let s := secret k.1
  let v := representative z.2
  let q := pilot s v
  let c := center s v z.1
  let R := k.2.1
  intro x hx hr
  apply le_of_not_gt
  intro hn
  rw [← hr] at hn
  rw [show reference s v z.1 (keyErrors (raw x)) t =
    Coupled.attempt q t c positive (keyErrors (raw x)) from rfl,
    ← sum_eq q t R c x hx,score_eq q t R c x hx] at hn
  obtain ⟨j,hj⟩ := near_bit (withRing q R) l ((replay q t R c).toLookup admissible)
    admissible x hn
  rw [←word_eq q t R c x hx,hr] at hj
  have hp : readPhase q (Merge.result t k z) = readPhase s (Merge.result t k z) := by
    unfold Merge.result
    rw [read_extract,read_extract]
    rfl
  change Within (readPhase q (Merge.result t k z)).val _ _ at hj
  rw [hp] at hj
  exact fixed i d l hd hl s (Merge.result t k z) h j hj
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
