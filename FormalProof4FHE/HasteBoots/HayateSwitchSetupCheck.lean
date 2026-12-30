module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupReader

@[expose] public section
/-! Exhaustive success and failure paths of checked for a fixed immutable input. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
variable (x : Bytes)

theorem trailing (b : Byte) (ys : Bytes) :
    Returns (readyProbe x (b::ys)) 11 error := by
  let e : Frame := ⟨30,[(30,.empty)],()⟩
  have bad : Path (readyProbe x (b::ys)) 6 e := fun _ => ⟨rfl,rfl,rfl,trivial⟩
  refine Code.Total.after (k := 5) ?_ bad le_rfl
  intro bank
  refine ⟨_,(),rfl,?_⟩
  change Cell.data 1 _ = Cell.data 1 _
  congr 1
  funext i
  cases i <;> rfl

theorem too_long (fit : n*8 < 2^64) (gt : n*8 < x.length) :
    checked x n = some error := by
  have probe := probe_path x n fit gt.le
  cases eq : x.drop (n*8) with
  | nil =>
    have len := congrArg List.length eq
    rw [List.length_drop,List.length_nil] at len
    omega
  | cons b xs =>
    rw [eq] at probe
    exact from_path probe (trailing _ _ _) (by decide)

def scanned : Frame := ⟨34,[(3,bytes x),(32,.flag ((pieces x).any bad))],()⟩

theorem scan : Path (readyProbe x []) 8 (scanned x) := by
  intro b
  let m := (readyProbe x []).before checkVM Code.checkFile b 7
  change Code.Entry.has _ (Code.resume 32 34
    ((anyBad (m.slots 38) (pieces x)).map (fun v => (.flag v,m))))
  rw [anyBad_eq]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem canonical (h : (pieces x).any bad = false) : Returns (scanned x) 3 (ok (bytes x)) := by
  unfold scanned
  rw [h]
  intro bank
  refine ⟨_,(),rfl,?_⟩
  change Cell.data 0 _ = Cell.data 0 _
  congr 1
  funext i
  cases i <;> rfl

theorem noncanonical (h : (pieces x).any bad = true) : Returns (scanned x) 7 error := by
  let e : Frame := ⟨37,[(39,.empty)],()⟩
  have fail : Path (scanned x) 2 e := by
    rw [scanned,h]
    exact fun _ => ⟨rfl,rfl,rfl,trivial⟩
  refine Code.Total.after (k := 5) ?_ fail le_rfl
  intro bank
  refine ⟨_,(),rfl,?_⟩
  change Cell.data 1 _ = Cell.data 1 _
  congr 1
  funext i
  cases i <;> rfl


theorem checked_eq (fit : n*8 < 2^64) :
    checked x n = some (if valid x n then ok (bytes x) else error) := by
  rcases lt_trichotomy x.length (n*8) with h|h|h
  · rw [ite_eq_right (show ¬ valid x n from fun h' => h.ne h'.1)]
    exact too_short _ _ fit h
  · have path := probe_path x n fit h.ge
    rw [List.take_of_length_le h.le,List.drop_eq_nil_of_le h.le] at path
    have done := path.trans (scan x)
    cases eq : (pieces x).any bad with
    | false =>
      rw [ite_eq_left (show valid x n from ⟨h,eq⟩)]
      exact from_path done (canonical _ eq) (by decide)
    | true =>
      rw [ite_eq_right (show ¬ valid x n from fun h' => Bool.noConfusion (eq.symm.trans h'.2))]
      exact from_path done (noncanonical _ eq) (by decide)
  · rw [ite_eq_right (show ¬ valid x n from fun h' => h.ne h'.1.symm)]
    exact too_long _ fit h

theorem total_fits : Parameters.total*8 < 2^64 := by rw [Parameters.total_eq]; decide

theorem checked_iff :
    checked x Parameters.total = some (ok (bytes x)) ↔ ∃ a : Setup, x = Parameters.file a := by
  rw [checked_eq _ total_fits,← file_iff]
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    exact iff_of_false (by intro eq; cases eq) h

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
