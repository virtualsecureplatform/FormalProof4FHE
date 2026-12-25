module
public import FormalProof4FHE.HasteBoots.WhirDynamicLifetime
public import FormalProof4FHE.HasteBoots.TranscriptFrame

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13Encoding

open InputIndexedOracle
open TranscriptFrame (littleEndian littleEndian_length fromLittleEndian fromLittleEndian_littleEndian)
open WhirDynamicScript (Salt)
noncomputable section

def fixed (k : ℕ) (x : ℕ) (i : Fin k) : Byte :=
  (littleEndian k x)[i.val]'(by rw [littleEndian_length]; exact i.isLt)

theorem encoded (k x : ℕ) : List.ofFn (fixed k x) = littleEndian k x := by
  apply List.ext_getElem
  · rw [List.length_ofFn,littleEndian_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

def code (n k : ℕ) (bound : n ≤ 256^k) : Fin n ↪ (Fin k → Byte) where
  toFun i := fixed k i.val
  inj' := by
    intro i j eq
    have h := congrArg (fun f => fromLittleEndian (List.ofFn f)) eq
    change fromLittleEndian (List.ofFn (fixed k i.val)) =
      fromLittleEndian (List.ofFn (fixed k j.val)) at h
    rw [encoded,encoded,fromLittleEndian_littleEndian _ _ (i.isLt.trans_le bound),
      fromLittleEndian_littleEndian _ _ (j.isLt.trans_le bound)] at h
    exact Fin.ext h

def salt : Salt ↪ (Fin 32 → Byte) := code _ _ (by decide)

def slot {n : ℕ} (fit : n ≤ 2^64) : Fin n ↪ (Fin 8 → Byte) :=
  code n 8 (fit.trans (by decide))

theorem frame {n : ℕ} (fit : n ≤ 2^64) (i : Fin n) (s : Salt)
    (w : World) (msg : Input) (pos : ℕ) :
    let z := WhirDynamicSecurity.realize (slot fit) salt (fun _ => s,w)
    ((z i).2 s).2 (.inl (msg,pos)) =
      w (.inl (littleEndian 8 i.val ++ (littleEndian 32 s.val ++ (1 :: msg)),pos)) := by
  change w (.inl (List.ofFn (fixed 8 i.val) ++
    (List.ofFn (fixed 32 s.val) ++ (1 :: msg)),pos)) = _
  rw [encoded,encoded]

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13Encoding
