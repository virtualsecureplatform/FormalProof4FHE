module
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderWire

@[expose] public section
/-! Recover all three ciphertexts and reject noncanonical Goldilocks words or incorrect mask lengths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDecoderClaim
open NativeFields (Goldilocks goldilocksModulus)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeGoldPbsSetupWire (Statement)
open WhirPbsRows (Ciphertext)
open WhirHonestDecoderWire (Words Header)
open WhirPbsRelation (Claim)
noncomputable section

abbrev Triple (d : ℕ) := Ciphertext d × Ciphertext d × Ciphertext d

def word (x : Goldilocks) : GoldWord := ⟨x.val,x.val_lt.trans_le (by decide)⟩

theorem value (x : Goldilocks) : goldValue (word x) = x := ZMod.natCast_zmod_val x

variable {d : ℕ}

def mask (hd : d < 2^64) (v : Ciphertext d) : Words :=
  ⟨List.ofFn (fun i => word (v.mask i)),by simpa using hd⟩

def cipher (d : ℕ) (m : Words) (b : GoldWord) : Ciphertext d :=
  ⟨fun i => goldValue (m.val[i.val]?.getD 0), goldValue b⟩

def encode (hd : d < 2^64) (t : Triple d) : Statement :=
  ⟨mask hd t.1,word t.1.body,mask hd t.2.1,word t.2.1.body,mask hd t.2.2,word t.2.2.body⟩

def unpack (d : ℕ) (s : Statement) : Triple d :=
  (cipher d s.leftA s.leftB,cipher d s.rightA s.rightB,cipher d s.outputA s.outputB)

def read (hd : d < 2^64) (s : Statement) : Option (Triple d) :=
  let x := unpack d s
  if encode hd x = s then some x else none

theorem decodeCipher (hd : d < 2^64) (v : Ciphertext d) :
    cipher d (mask hd v) (word v.body) = v := by
  have eq : (fun i : Fin d => goldValue ((mask hd v).val[i.val]?.getD 0)) = v.mask := by
    funext i
    simp [mask,i.isLt,value]
  unfold cipher
  rw [eq,value]

theorem roundtrip (hd : d < 2^64) (t : Triple d) : read hd (encode hd t) = some t := by
  have eq : unpack d (encode hd t) = t := by
    simp only [unpack,encode,decodeCipher]
  simp only [read,eq,ite_true]

theorem exact (hd : d < 2^64) (s : Statement) (t : Triple d) :
    read hd s = some t ↔ encode hd t = s := by
  refine ⟨fun h => ?_,fun eq => eq ▸ roundtrip hd t⟩
  unfold read at h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    assumption
  · cases h

structure Parameters where
  header : Header
  nz : NeZero header.setup.config.n.val
  shape : header.setup.config.lwe.val ≤ header.setup.config.n.val
  brLevels : ℕ
  ksLevels : ℕ
  key : NativePBS.PublicKey goldilocksModulus header.setup.config.n.val
    header.setup.config.lwe.val brLevels ksLevels

def claim (p : Parameters) (t : Triple p.header.setup.config.lwe.val) : Claim :=
  let c := p.header.setup.config
  ⟨c.n.val,p.nz,c.lwe.val,p.shape,p.brLevels,p.ksLevels,c.brBits.val,c.ksBits.val,
    c.lutStep.val,p.key,(t.1,t.2.1),t.2.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestDecoderClaim
