module
public import FormalProof4FHE.HasteBoots.HayateFixtureReader
public import FormalProof4FHE.HasteBoots.HayateFixtureWire

@[expose] public section
/-!
# A canonical public statement export

Successful decoding fixes every transport byte as well as all
public comparisons. For each choice of the public key the two
accounts give the same result of canonical trace recovery. The
verification of arbitrary proof bytes is a separate question.
-/
namespace FormalProof4FHE.HasteBoots.HayateFixture

open InputIndexedOracle (Input)
open HayateFixtureWire (Packet codec data)
open HayateFixtureData (Contents Matches)
open HayateCircuit (Claim)
open HayateStatementWords (Key handoff value)
open HayatePublicClaim (recorded normal)
open HayateExtractor (recover)
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000

structure Result where
  raw : Packet
  parsed : Contents raw.1.layout raw.1.count

def read (xs : Input) : Option Result :=
  (NativeExactCodec.read codec xs).bind fun z =>
    (HayateFixtureReader.read z.1.layout z.1.small (data z)).map (Result.mk z)

variable (xs : Input) (r : Result)

def Valid := codec.encode r.raw = xs ∧ Matches (data r.raw) r.parsed r.raw.1.small

theorem exact : read xs = some r ↔ Valid xs r := by
  rw [read,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨z,seen,h⟩
    obtain ⟨y,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨NativeExactCodec.read_sound _ _ _ seen,(HayateFixtureReader.exact _ _ _ _).mp ok⟩
  rintro ⟨h,ok⟩
  exact ⟨r.raw,(NativeExactCodec.read_iff ..).mpr h,
    Option.map_eq_some_iff.mpr ⟨r.parsed,(HayateFixtureReader.exact _ _ _ _).mpr ok,rfl⟩⟩

theorem unique {s : Result} (a : Valid xs r) (b : Valid xs s) : r = s :=
  Option.some.inj (((exact _ _).mpr a).symm.trans ((exact _ _).mpr b))

noncomputable section

variable (key : Key) (ok : read xs = some r)

local notation "b" => data r.raw
local notation "x" => r.parsed.x
local notation "y" => r.parsed.y

def claim : Claim r.raw.1.count :=
  ⟨⟨1,key,fun i => ((b).gates i).1⟩,fun i => handoff ((x).2.2.2.2.2.2 i),
    fun i => ((b).gates i).2⟩

include ok

theorem statement : recorded key x = normal r.raw.1.layout (claim r key) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,same,_⟩ := (exact xs r).mp ok
  apply HayatePublicClaim.sent
  refine ⟨rfl,rfl,fun i => ⟨(same i).1,rfl,(same i).2⟩⟩

theorem repeated (i : Fin r.raw.1.count) :
    handoff ((y).2.2.1 i) = (claim r key).handoff i ∧
    value ((y).2.2.2.1 i,(y).2.2.2.2.1 i) = (claim r key).outputs i := by
  obtain ⟨_,_,_,_,_,_,_,_,copies,_⟩ := (exact xs r).mp ok
  exact HayatePublicClaim.same_statement _ _ _ _ (statement xs r key ok) copies i

theorem recovered : recover (recorded key x) = recover (claim r key) := by
  rw [statement xs r key ok,HayatePublicClaim.recovered]

theorem sizes :
    (b).main.length = HayateGeometry.tables r.raw.1.layout r.raw.1.count ∧ (b).key.length = HayateLocations.keyCount r.raw.1.count := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,c⟩ := (exact xs r).mp ok
  rw [← a,← c]
  exact ⟨HayateParentRoots.size ..,HayateParentRoots.key_size ..⟩

end
end FormalProof4FHE.HasteBoots.HayateFixture
