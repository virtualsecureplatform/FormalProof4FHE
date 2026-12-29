module
public import FormalProof4FHE.HasteBoots.HayateExtractor
public import FormalProof4FHE.HasteBoots.HayateLocations
public import FormalProof4FHE.HasteBoots.HayatePayload

@[expose] public section
/-!
# Public gate bytes and canonical recovery

The v16 frame names both inputs. PrefixAcc sends their sum and
a LUT. With the accepted stride-one NAND table, any pair with
that sum gives the same front end and exactly the same canonical
trace. Raw little-endian coefficients are compared only after
reduction to Goldilocks.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementWords

open NativePrefixCodec (Codec product fixed)
open WhirMultiProof (Raw baseValue)
open WhirProofBytes (word)
open HayateRadix (F p)
open HayateTransform (Pair)
open HayateLocations (Version)
open HayateCircuit (Claim)
open HayateExtractor (recover)
open HayateKnowledge (relation Witness)
open NativePublic (add nandLut frontend)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

abbrev Mask := Fin 728 → Raw
abbrev Cipher := Mask × Raw
abbrev Lut := Fin 1024 → Raw
abbrev Acc := Fin 2048 → Raw
abbrev C := NativePublic.Ciphertext p 728
abbrev Inputs := NativePBS.Inputs p 728
abbrev Key := NativePBS.PublicKey p 1024 728 8 13

def Operands : Version → Type
  | .fused => Cipher × Cipher
  | .prefixed => Cipher × Lut

abbrev Gate (v : Version) := Operands v × Cipher

def mask : Codec Mask := fixed word 728 (by decide)
def cipher : Codec Cipher := product mask word
def table : Codec Lut := fixed word 1024 (by decide)
def accumulator : Codec Acc := fixed word 2048 (by decide)

def operands : (v : Version) → Codec (Operands v)
  | .fused => product cipher cipher
  | .prefixed => product cipher table

def gate (v : Version) : Codec (Gate v) := product (operands v) cipher

def value (x : Cipher) : C := ⟨baseValue ∘ x.1,baseValue x.2⟩
def handoff (x : Acc) : Pair := fun half i =>
  baseValue (x ⟨(if half then 1024 else 0) + i.val,by split <;> omega⟩)

theorem halves (x : Acc) (i : Fin 1024) :
    handoff x false i = baseValue (x ⟨i.val,by omega⟩) ∧
    handoff x true i = baseValue (x ⟨1024+i.val,by omega⟩) := by
  simp [handoff]

theorem residue (x : Raw) : (baseValue x).val = x.val % p := ZMod.val_natCast _ _

theorem nand (i : Fin 1024) :
    (nandLut 1 i : F) =
      if i.val < 768 then (↑(p/8) : F) else -(↑(p/8) : F) := by
  simp [nandLut,Nat.mod_one,p]

def inputs : (v : Version) → Operands v → Inputs
  | .fused, x => (value x.1,value x.2)
  | .prefixed, x => (value x.1,⟨0,0⟩)

def allowed : (v : Version) → Operands v → Prop
  | .fused, _ => True
  | .prefixed, x => ∀ i, baseValue (x.2 i) = nandLut 1 i

def sent : (v : Version) → Operands v → Inputs → Prop
  | .fused, x, y => value x.1 = y.1 ∧ value x.2 = y.2
  | .prefixed, x, y => value x.1 = add y.1 y.2 ∧ ∀ i, baseValue (x.2 i) = nandLut 1 i

theorem represented (v : Version) (x : Operands v) (valid : allowed v x) :
    sent v x (inputs v x) := by
  cases v
  · exact ⟨rfl,rfl⟩
  refine ⟨?_,valid⟩
  simp [inputs,add]

theorem combined (v : Version) (x : Operands v) (y : Inputs) (ok : sent v x y) :
    add (inputs v x).1 (inputs v x).2 = add y.1 y.2 := by
  cases v
  · exact congrArg₂ add ok.1 ok.2
  exact ((represented .prefixed x ok.2).1).symm.trans ok.1

theorem front {x y : Inputs} (h : add x.1 x.2 = add y.1 y.2) :
    frontend (n := 1024) 1 x.1 x.2 = frontend 1 y.1 y.2 := by
  unfold frontend
  rw [h]

variable {k : ℕ} (v : Version) (key : Key) (g : Fin k → Gate v) (a : Fin k → Acc)

def claim : Claim k :=
  ⟨⟨1,key,fun i => inputs v (g i).1⟩,fun i => handoff (a i),fun i => value (g i).2⟩

def Matches (c : Claim k) :=
  c.statement.stride = 1 ∧ c.statement.key = key ∧
  ∀ i, sent v (g i).1 (c.statement.inputs i) ∧ handoff (a i) = c.handoff i ∧
    value (g i).2 = c.outputs i

theorem valid (h : ∀ i, allowed v (g i).1) : Matches v key g a (claim v key g a) :=
  ⟨rfl,rfl,fun i => ⟨represented v _ (h i),rfl,rfl⟩⟩

theorem equivalent (c : Claim k) (ok : Matches v key g a c) (w : Witness k) :
    relation (claim v key g a) w ↔ relation c w := by
  apply forall_congr'
  intro i
  obtain ⟨sum,acc,out⟩ := ok.2.2 i
  have h := front (combined v _ _ sum)
  simp only [claim,Protocol15BatchSecurity.GoldPbsBatchInstance.gate,CanonicalPBS.Relation,
    ok.1,ok.2.1,acc,out,h]

theorem recovery (c : Claim k) (ok : Matches v key g a c) :
    recover (claim v key g a) = recover c := by
  have same (w : Witness k) : recover (claim v key g a) = some w ↔ recover c = some w := by
    rw [HayateExtractor.sound,HayateExtractor.sound,equivalent _ _ _ _ _ ok]
  cases eq : recover (claim v key g a) with
  | some w => exact ((same w).mp eq).symm
  | none =>
    cases other : recover c with
    | none => rfl
    | some w => exact eq.symm.trans ((same w).mpr other)

end
end FormalProof4FHE.HasteBoots.HayateStatementWords
