module
public import FormalProof4FHE.HasteBoots.HayateJointSeedBytes

@[expose] public section
/-! The parser is a fixed function of the child XOF input. The
context and public commitments themselves do not enter the resulting
layout. Slot and shape validation bind those separately. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open NativePrefixCodec (product vector)
open NativeByteCodec (digest)
open WhirProofBytes (Vec)
open NativeTranscript (utf8)
open HayatePayload (Stream message fields)
open TranscriptFrame (decodeAll encodeMany littleEndian)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace Seed

variable {t cap dense : ℕ} {pre : Stream} {a : Tables t} {fit : t < 2^64}
    {x v : Vec HayateLeaves.Sextic}

abbrev Output := Σ n, Layout n

def result (a : Tables t) (ok : WhirTableSlots.Valid a cap) : Output :=
  ⟨_,Directory.layout a ok⟩

theorem result_eq {t' cap' : ℕ} {b : Tables t'} {ok : WhirTableSlots.Valid a cap}
    {ok' : WhirTableSlots.Valid b cap'} {fit' : t' < 2^64} {u w : Vec HayateLeaves.Sextic}
    (eq : pack a fit x v = pack b fit' u w)
    (rows : List.ofFn a.rows = List.ofFn b.rows) : result a ok = result b ok' := by
  have len := congrArg List.length rows
  simp only [List.length_ofFn] at len
  subst t'
  obtain ⟨tree,slot,count,_⟩ := Prod.mk.inj eq |>.imp_right (fun h =>
    (Prod.mk.inj h).imp_right Prod.mk.inj)
  have trees : (fun j => (a.desc j).tree) = fun j => (b.desc j).tree :=
    List.ofFn_injective (congrArg Subtype.val tree)
  have slots : (fun j => (a.desc j).slot) = fun j => (b.desc j).slot :=
    List.ofFn_injective (congrArg Subtype.val slot)
  have counts : (fun j => (a.desc j).count) = fun j => (b.desc j).count :=
    List.ofFn_injective (congrArg Subtype.val count)
  have descriptors : a.desc = b.desc := by
    funext j
    have eq := congr (congr (congrArg WhirMultiProof.Descriptor.mk (congrFun trees j)) (congrFun slots j))
      (congrFun counts j)
    exact eq
  have r := List.ofFn_injective rows
  cases a
  cases b
  dsimp only at descriptors r
  subst_vars
  rfl

def fits (dense : ℕ) (pre : Stream) (u : Payload) (out : Output) :=
  ∃ t cap, ∃ a : Tables t, ∃ ok : WhirTableSlots.Valid a cap, ∃ fit : t < 2^64,
    ∃ x v, pack a fit x v = u ∧ readRows dense pre u = some (List.ofFn a.rows) ∧ out = result a ok

theorem unique {u : Payload} {r s : Output} (h : fits dense pre u r) (g : fits dense pre u s) :
    r = s := by
  obtain ⟨_,_,_,_,_,_,_,rfl,h,rfl⟩ := h
  obtain ⟨_,_,_,_,_,_,_,eq,g,rfl⟩ := g
  exact result_eq eq.symm (Option.some.inj (h.symm.trans g))

def parse (dense : ℕ) : Parse := fun bytes => do
  let (pre,u) ← readKey bytes
  if h : ∃ out, fits dense pre u out then some h.choose else none

theorem parse_key (ok : WhirTableSlots.Valid a cap)
    (valid : ∀ f ∈ stream pre (pack a fit x v), TranscriptFrame.Valid f)
    (rows : readRows dense pre (pack a fit x v) = some (List.ofFn a.rows)) :
    parse dense (key pre (pack a fit x v)) = some (result a ok) := by
  have h : fits dense pre (pack a fit x v) (result a ok) :=
    ⟨t,cap,a,ok,fit,x,v,rfl,rows,rfl⟩
  have ex : ∃ r, fits dense pre (pack a fit x v) r := ⟨_,h⟩
  rw [parse,read_key _ _ valid]
  change (if h : ∃ r, fits dense pre (pack a fit x v) r then some h.choose else none) = _
  rw [dite_eq_left ex,unique ex.choose_spec h]

theorem explicit (maps : Fin t → HayateDeferredBytes.Layout)
    (layout : HayatePayload.fields layoutLabel pre =
      [(NativePrefixCodec.fixed HayateDeferredBytes.layout t fit).encode maps])
    (counts : ∀ i, (maps i).1.val = a.rows i) :
    readRows dense pre (pack a fit x v) = some (List.ofFn a.rows) := by
  rw [explicit_rows _ (listOf fit maps) layout]
  simp only [listOf,List.map_ofFn,Function.comp_def,counts]

theorem uniform (layout : HayatePayload.fields layoutLabel pre = [])
    (counts : ∀ j, a.rows j = if x.val.length = 11 then 1 else dense) :
    readRows dense pre (pack a fit x v) = some (List.ofFn a.rows) := by
  rw [implicit_rows _ layout]
  simp only [pack,listOf,List.length_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h k
    rw [List.getElem_replicate,List.getElem_ofFn,counts]
    rfl

end Seed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
