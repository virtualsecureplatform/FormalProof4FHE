import FormalProof4FHE.HasteBoots.HayateFixture

/-!
Read public fixtures produced with HAYATE_AUDIT_PUBLIC. The verified
reader checks the entire canonical transport and both inner role
statements. The structural parser below only locates mutation sites
in a fixture that has already passed that reader.
-/

open FormalProof4FHE.HasteBoots
open InputIndexedOracle (Input)
open NativePrefixCodec (Codec fixed product usize)
open NativeByteCodec (digest)
open HayateStatementWords (cipher)

namespace PublicFixture

abbrev Parser := StateT Input (Except String)

def parse {A : Type} (codec : Codec A) (what : String) : Parser A :=
  fun input => match codec.read input with
    | some x => .ok x
    | none => .error ("invalid " ++ what)

def take (n : ℕ) : Parser Input := fun input =>
  let p := input.take n
  if p.length = n then .ok (p,input.drop n) else .error "truncated fixture"

def blob : Parser Input := do
  let len ← parse usize "blob length"
  take len.val

/-- Locate parts of an already checked test tuple for negative tests.
The production reader does not rely on these offsets. -/
def probeSites (total : ℕ) : Parser (List (String × ℕ) × ℕ × Input) := do
  let pos : Parser ℕ := do return total - (← getThe Input).length
  let _ ← take 10
  let count ← parse usize "gate count"
  let afterCount ← getThe Input
  let profile ← pos
  let _ ← parse digest "profile"
  let data ← blob
  let setup := (← pos) - data.length
  let mut sites := [("profile",profile), ("suite",setup+65), ("setup",setup+data.length-1)]
  let n ← parse usize "frame count"
  for j in List.range n.val do
    let label ← blob
    let atDraw ← pos
    sites := (s!"label {j}",atDraw-label.length) :: sites
    let _ ← parse usize "position"
    sites := (s!"position {j}",(← pos)-1) :: sites
    let _ ← blob
    sites := (s!"payload {j}",(← pos)-1) :: sites
  let k := count.val
  let _ ← parse (fixed (product cipher (product cipher cipher)) k count.isLt) "gates"
  sites := ("output reference",(← pos)-1) :: sites
  for label in ["rotation roots","switching roots"] do
    let _ ← parse (NativePrefixCodec.vector digest) label
    sites := (label,(← pos)-1) :: sites
  let hd ← blob
  let retries ← pos
  sites := ("typed header",retries-hd.length) :: ("trusted profile",retries-1) :: sites
  return (sites,retries,252 :: TranscriptFrame.littleEndian 4 k ++ afterCount)

def reject (name : String) (bytes : Input) : IO Unit := do
  if (HayateFixture.read bytes).isSome then throw (IO.userError s!"accepted changed {name}")

def selfTest (bytes : Input) : IO Unit := do
  let .ok ((sites,retries,longCount),_) := probeSites bytes.length bytes
    | throw (IO.userError "cannot locate test fields")
  for (name,i) in sites do
    let some b := bytes[i]? | throw (IO.userError s!"invalid test offset for {name}")
    reject name (bytes.set i (b+1))
  reject "nonminimal gate count" (bytes.take 10 ++ longCount)
  reject "nonminimal retry count" (bytes.take retries ++ [251,0,0])
  reject "invalid layout" (bytes.set 9 2)
  reject "invalid tag" (bytes.set 0 0)
  reject "retry position" (bytes.take retries ++ [1,0])
  reject "truncated tuple" bytes.dropLast
  reject "trailing bytes" (bytes ++ [0])
  IO.println s!"rejected {sites.length+7} altered fixtures"

end PublicFixture

def main (args : List String) : IO Unit := do
  let test := args.head? == some "--self-test"
  let negative := args.head? == some "--expect-reject"
  let files := if test || negative then args.drop 1 else args
  if files.isEmpty then throw (IO.userError "expected public fixture paths")
  for path in files do
    let data ← IO.FS.readBinFile path
    let input : Input := data.data.toList.map fun b => b.toFin
    if negative then
      PublicFixture.reject path input
      IO.println s!"{path} rejected"
    else
      let some result := HayateFixture.read input
        | throw (IO.userError s!"{path} invalid or inconsistent HayatePQ2 export")
      let h := result.raw.1
      let layout := if h.layout = .fused then 16 else 17
      IO.println s!"{path} checked v{layout}, gates={h.count}"
      if test then PublicFixture.selfTest input
