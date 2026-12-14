import FormalProof4FHE.HasteBoots.WhirEnvelope

open FormalProof4FHE.HasteBoots
open WhirProofBytes
open WhirMultiProof (Raw Quartic)
open WhirPublicRounds (Poly)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input)

def blockDigest (s : ℕ) : Digest := fun i => Fin.ofNat 256 (s+i.val)

def two {A : Type} (a b : A) : Vec A := ⟨[a,b],by simp⟩
def one {A : Type} (a : A) : Vec A := ⟨[a],by simp⟩
def path (s : ℕ) : Path := two (blockDigest s) (blockDigest (s+1))
def rawWord (n : ℕ) : Raw := Fin.ofNat _ n
def value (s : ℕ) : Quartic := fun i => rawWord (s+i.val)
def checks {n : ℕ} (s : ℕ) : Fin n → Poly :=
  fun i j => value (s + 12*i.val + 4*j.val)
def op {k : ℕ} (s : ℕ) : Ext k :=
  (one (fun j => value (1000*s+4*j.val)),path s)

def fixture : Fields :=
  ((fun i => blockDigest (1+i.val),![0,250,251,65536],![1,65535,65536,4294967295]),
   (blockDigest 5,value (2^64-4),one (fun j => rawWord (32+j.val)),path 6),
   checks 100,
   ((fun i => one (fun j => rawWord (0x1122334455667700+4*i.val+j.val))),
    ⟨[path 10,path 11,path 12,path 13],by simp⟩),
   ((blockDigest 20,value 200,checks 300,250),
    (blockDigest 21,value 204,op 31,checks 400,251),
    (blockDigest 22,value 208,op 32,checks 500,4294967296)),
   (fun j => value (600+4*j.val),op 40,18446744073709551615))

def pack {A : Type} {n : ℕ} (a : Fin n → A) (h : n < 2^64 := by decide) : Vec A :=
  ⟨List.ofFn a,by simpa using h⟩

def opened {k : ℕ} (s : ℕ) (h : 2^k < 2^64) : WhirEnvelope.Ext :=
  (one (pack (fun j : Fin (2^k) => value (1000*s+4*j.val)) h),path s)

def plain : WhirEnvelope.Shared :=
  ((pack fixture.1.1,pack fixture.1.2.1,pack fixture.1.2.2),none,
    pack (checks (n := 2) 100),
    pack (fun i : Fin 4 => one (pack (fun j : Fin 4 => rawWord (0x1122334455667700+4*i.val+j.val)))),
    fixture.2.2.2.1.2,
    ⟨[(blockDigest 20,value 200,none,pack (checks (n := 3) 300),250),
      (blockDigest 21,value 204,some (opened (k := 3) 31 (by decide)),pack (checks (n := 3) 400),251),
      (blockDigest 22,value 208,some (opened (k := 3) 32 (by decide)),pack (checks (n := 1) 500),4294967296)],by simp⟩,
    pack (fun j : Fin 64 => value (600+4*j.val)),some (opened (k := 1) 40 (by decide)),18446744073709551615)

def rows : WhirEnvelope.Rows := one (one (two 73 74))
def cross : WhirEnvelope.Matrix := one (two (value 75) (value 79))
def zk : WhirEnvelope.Zk :=
  (blockDigest 43,value 107,value 111,value 115,two (value 119) (value 123),
    one (one 127),path 44,one (value 128),one (value 132))
def lift (z : Option WhirEnvelope.Zk) : WhirEnvelope.Lift :=
  ((one (blockDigest 41),one 251,one 65536),one (one (value 83)),one (one (value 87)),
   (pack (checks (n := 1) 91),rows,one (path 42),⟨[],by simp⟩,one (value 103),none,65536),z)

def masked : WhirEnvelope.Shared :=
  (plain.1,some (blockDigest 5,value (2^64-4),
    one (pack (fun i : Fin 16 => rawWord (32+i.val))),path 6),plain.2.2)

def aux : WhirEnvelope.Aux 2 :=
  ((blockDigest 45,blockDigest 46),
   ⟨value 196,fun i j => value (200+16*i.val+4*j.val),fun i => value (232+4*i.val)⟩,
   fun i => value (248+4*i.val),fixture)

def parent (n : NativeUsizeMessage.Usize) : WhirAuxFork.Parent :=
  ⟨[],by simp,(15,0,n,blockDigest 45,blockDigest 47,blockDigest 48,blockDigest 46)⟩

def template : WhirForkVerifier.Wire 2 :=
  ⟨fun _ => value 0,aux.2.1,aux.2.2.1,groups fixture,fun _ _ => false,
    blockDigest 0,value 0,proof fixture⟩

def casesList : List WhirEnvelope.Proof :=
  [.plain plain,.lifted (rows,lift none),.deferredPlain (one (value 136),plain),
   .deferredLifted (one rows,cross,lift none),
   .blinded (pack (fun i : Fin 12 => value (140+4*i.val)),value 188,masked),
   .blindedLifted (one rows,cross,value 192,lift (some zk))]

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the native fixture path")
  let bytes ← IO.FS.readBinFile file
  let stream : Input := bytes.data.toList.map (fun b => b.toFin)
  let expected := codec.encode fixture
  let input := stream.take expected.length
  unless input == expected do
    let first := (input.zip expected).findIdx (fun (x,y) => x != y)
    throw (IO.userError s!"first difference at {first}, Rust length {input.length}, Lean length {expected.length}")
  let some (a,rest) := codec.read (input ++ [7,8]) | throw (IO.userError "prefix read failed")
  unless rest == [7,8] && codec.encode a == input do
    throw (IO.userError "incorrect prefix read")
  unless (NativeExactCodec.read codec input).isSome do
    throw (IO.userError "exact read failed")
  for bad in [input.dropLast,input ++ [1],input.set 0 3,[251,4,0] ++ input.drop 1] do
    if (NativeExactCodec.read codec bad).isSome then
      throw (IO.userError "exact read accepted altered framing")
  IO.println s!"Matched {input.length} bytes and checked prefix, exact and rejection cases."
  let c := WhirEnvelope.codec
  let mut rest := stream.drop expected.length
  for p in casesList do
    let want := c.encode p
    let part := rest.take want.length
    unless part == want do
      throw (IO.userError s!"envelope mismatch at offset {stream.length - rest.length}")
    let some (v,tail) := c.read rest | throw (IO.userError "envelope read failed")
    unless tail == rest.drop want.length && c.encode v == part do
      throw (IO.userError "envelope boundary error")
    unless (NativeExactCodec.read c part).isSome do
      throw (IO.userError "envelope exact read failed")
    for bad in [part.set 0 6,part.dropLast,part ++ [0],[251,part.headD 0,0] ++ part.drop 1] do
      if (NativeExactCodec.read c bad).isSome then
        throw (IO.userError "accepted altered envelope")
    rest := tail
  let batch := WhirEnvelope.batch (k := 2) (by decide)
  unless rest == batch.encode aux && (NativeExactCodec.read batch rest).isSome do
    throw (IO.userError "auxiliary batch mismatch")
  unless (WhirEnvelope.readFor (parent 4) template rest).isSome do
    throw (IO.userError "matching parent rejected")
  if (WhirEnvelope.readFor (parent 5) template rest).isSome then
    throw (IO.userError "accepted wrong gate depth")
  for pos in [0,64] do
    let altered := rest.set pos 0
    unless (NativeExactCodec.read batch altered).isSome &&
        (WhirEnvelope.readFor (parent 4) template altered).isNone do
      throw (IO.userError "parent root check failed")
  -- Gate count follows two digests and y. Cross count follows the two cubics and terminal.
  let gates := 128+33
  let crossAt := gates+1+3*4*33
  for bad in [rest.set gates 3,rest.set crossAt 11,rest.set crossAt 13,rest.dropLast,rest ++ [0]] do
    if (NativeExactCodec.read batch bad).isSome then
      throw (IO.userError "accepted altered batch framing")
  IO.println s!"Matched {stream.length} bytes including all six envelopes and the auxiliary batch."
