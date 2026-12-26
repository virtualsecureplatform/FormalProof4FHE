import FormalProof4FHE.HasteBoots.WhirEnvelope

/- Generate a nonuniform canonical auxiliary batch using the protocol codec. -/
namespace BatchFixture
open FormalProof4FHE.HasteBoots
open WhirMultiProof (Quartic Raw)
open NativeRootMessage (Digest)

def hash (n : ℕ) : Digest := fun i => Fin.ofNat _ (n + i.val)
def scalar (n : ℕ) : Quartic := fun i => Fin.ofNat _ (n + i.val)
def poly (n : ℕ) : WhirPublicRounds.Poly := fun i => scalar (n + i.val * 4)
def four (n : ℕ) : WhirGateWire.Four := fun i => scalar (n + i.val * 4)
def one {A : Type} (x : A) : WhirProofBytes.Vec A := ⟨[x],by simp⟩
def ext (k n : ℕ) : WhirProofBytes.Ext k :=
  (one (fun i => scalar (n + 4*i.val)),one (hash n))
def fields : WhirProofBytes.Fields :=
  ((fun i => hash (20+i.val),![0,250,251,65536],![1,255,65535,4294967295]),
   (hash 30,scalar 40,one (fun i => Fin.ofNat _ (50+i.val)),one (hash 60)),
   fun i => poly (70+12*i.val),
   (fun i => one (scalar (100+4*i.val)),one (one (hash 120))),
   ((hash 130,scalar 140,fun i => poly (150+12*i.val),250),
    (hash 190,scalar 200,ext 3 210,fun i => poly (250+12*i.val),251),
    (hash 30,scalar 300,ext 3 310,fun _ => poly 350,65536)),
   (fun i => scalar (370+4*i.val),ext 1 640,4294967296))

def sample : WhirEnvelope.Aux 11 :=
  ((hash 1,hash 2),⟨scalar (2^64-1),fun i => four (4+16*i.val),four 200⟩,
    fun i => scalar (220+4*i.val),fields)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected an output file")
  let bytes := (WhirEnvelope.batch (k := 11) (by decide)).encode sample
  IO.FS.writeBinFile path ⟨(bytes.map fun b => UInt8.ofNat b.val).toArray⟩

end BatchFixture
def main := BatchFixture.main
