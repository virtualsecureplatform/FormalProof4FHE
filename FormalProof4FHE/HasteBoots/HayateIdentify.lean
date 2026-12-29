module
public import FormalProof4FHE.HasteBoots.HayateTypedInput
import all Init.Data.String.Defs

@[expose] public section
/-!
# Unambiguous challenge shape at a byte address

Read the last request and its immediately preceding type marker.
The projection is used only on inputs with a checked suffix.
The exceptional-set charge is determined separately by the slot.
-/
namespace FormalProof4FHE.HasteBoots.HayateIdentify

open InputIndexedOracle (Input World)
open NativeTranscript (Transcript appendBytes requestInput utf8)
open TranscriptFrame (Frame encode encodeMany decodeAll lengthLimit littleEndian fromLittleEndian)
open HayateDomains (framed challenge)
open HayateCollector (prime)
open HayateDrawPlan (Kind Draw Entry)
open HayateDrawSizes (Fits)
open HayateFieldRequest (address)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

open HayateTypedInput (typed marker basis field last pre suffix query matchesDraw)

theorem utf8_injective : Function.Injective utf8 := by
  have h : Function.Injective (fun b : UInt8 =>
      (⟨b.toNat % 256,Nat.mod_lt _ (by decide)⟩ : Fin 256)) := by
    intro x y eq
    have t := congrArg Fin.val eq
    simp only [Nat.mod_eq_of_lt (show x.toNat < 256 from UInt8.toNat_lt x),
      Nat.mod_eq_of_lt (show y.toNat < 256 from UInt8.toNat_lt y)] at t
    exact UInt8.toNat_inj.mp t
  intro x y e
  have z := ByteArray.ext (Array.ext' (List.map_injective_iff.mpr h e))
  cases x with
  | ofByteArray a ha =>
    cases y with
    | ofByteArray b hb =>
      change a = b at z
      cases z
      rfl

def kind (ps : List Frame) (e : Frame) : Kind :=
  if e.kind = 2 then .cosets (fromLittleEndian e.message / 8)
  else if ps.getLast?.map Frame.label = some (utf8 "extension basis") then .extension
  else .prime (fromLittleEndian (e.message.drop 16))

def projection (x : Input) : Option (Input × Kind) := do
  let frames ← decodeAll x
  let e ← frames.getLast?
  return (e.label,kind frames.dropLast e)

theorem parse (ps : List Frame) (d : Draw) (fits : Fits d) :
    let a := utf8 d.label
    let e := last a d.kind
    (e.label,kind (ps ++ pre d.kind) e) = (a,d.kind) := by
  obtain ⟨label,k,c⟩ := d
  cases k with
  | prime n =>
    change 6 ≤ n ∧ n ≤ 548 at fits
    have fn : n < 256^8 := lt_of_le_of_lt fits.2 (by decide)
    have ne : utf8 "field challenge kind" ≠ utf8 "extension basis" := by decide +kernel
    have drop : (littleEndian 16 prime ++ littleEndian 8 n).drop 16 = littleEndian 8 n :=
      List.drop_left' (TranscriptFrame.littleEndian_length ..)
    simp [kind,pre,last,field,marker,ne,drop,
      TranscriptFrame.fromLittleEndian_littleEndian 8 n fn]
  | extension =>
    simp [kind,pre,last,field,basis]
  | cosets n =>
    change 80 ≤ n ∧ n ≤ 576 at fits
    have fn : n*8 < 256^8 := by omega
    simp [kind,last,TranscriptFrame.fromLittleEndian_littleEndian 8 (n*8) fn]

theorem decoded {d : Draw} {x : Input} (fit : Fits d) (ok : matchesDraw d x) :
    projection x = some (utf8 d.label,d.kind) := by
  obtain ⟨ps,e⟩ := ok
  rw [suffix,← List.append_assoc] at e
  simp [projection,e]
  exact Prod.mk.inj (parse ps d fit)

theorem unique {d e : Draw} {x : Input} (fit : Fits d) (fit' : Fits e)
    (one : matchesDraw d x) (two : matchesDraw e x) :
    d.label = e.label ∧ d.kind = e.kind := by
  have eq := Prod.mk.inj (Option.some.inj ((decoded fit one).symm.trans (decoded fit' two)))
  exact ⟨utf8_injective eq.1,eq.2⟩

theorem same_prefix {s t : Transcript} (a : framed s) (b : framed t)
    {d e : Draw} (fit : Fits d) (fit' : Fits e)
    (hd : (utf8 d.label).length < lengthLimit) (he : (utf8 e.label).length < lengthLimit)
    (eq : query s d = query t e) :
    s.input = t.input ∧ d.label = e.label ∧ d.kind = e.kind := by
  have one := HayateTypedInput.recognized s a d hd
  rw [eq] at one
  obtain ⟨name,k⟩ := unique fit fit' one (HayateTypedInput.recognized t b e he)
  rw [HayateTypedInput.encoded,HayateTypedInput.encoded,suffix,suffix,name,k] at eq
  exact ⟨List.append_inj_left' eq rfl,name,k⟩

end
end FormalProof4FHE.HasteBoots.HayateIdentify
