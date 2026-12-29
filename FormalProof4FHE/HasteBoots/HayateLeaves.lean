module
public import FormalProof4FHE.HasteBoots.HayateFixedBytes
public import FormalProof4FHE.HasteBoots.WhirMultiProof
public import FormalProof4FHE.HasteBoots.HayateBase

@[expose] public section
/-!
# PQ128 Merkle payloads and authentication

Each leaf is encoded at a fixed context, round, position and shape.
The three base-field formats have no per-element length. In WHE1
each element is a length-six sequence of raw u64 coefficients.
We apply the position-tagged bottom-up multiproof theorem before
mapping the raw residues to the field. Equal field elements can
have different wire encodings.

The frozen reader extracts only the payload from a preimage.
The path check always uses the full bytes including the expected
context. The extraction identity below holds at each checked
position, without assuming the reader knows a context digest.

A cache is a partial table of digest evaluations. All conclusions
about openings here are deterministic. No probability distribution
on an adversary's cache is assumed.
-/
namespace FormalProof4FHE.HasteBoots.HayateLeaves

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian littleEndian_length)
open HayateGoldSix (K basis)
open WhirMultiProof (Raw Cache raw raw_len raw_inj array array_inj array_len header
  plain plain_inj baseValue Collision Adds targets)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

abbrev Sextic := Fin 6 → Raw
def decode (x : Sextic) : K := basis.equivFun.symm fun j => baseValue (x j)
def element (x : Sextic) := littleEndian 8 6 ++ array raw x

theorem coordinates (x : Sextic) (i : Fin 6) :
    basis.equivFun (decode x) i = baseValue (x i) := by rw [decode,LinearEquiv.apply_symm_apply]

theorem element_inj : Function.Injective element :=
  fun _ _ h => array_inj raw_len raw_inj (List.append_cancel_left h)

theorem element_length (x : Sextic) : (element x).length = 56 := by
  rw [element,List.length_append,littleEndian_length,array_len _ raw_len]

structure Codec (P : Type) where
  encode : ℕ → P → Input
  unique : ∀ i, Function.Injective (encode i)
  fallback : P
  recover : Input → P
  recovered : ∀ i x, recover (encode i x) = x

/-- Any fixed-length header can be omitted when reading a frozen
    payload. Acceptance still hashes that header at every opened leaf. -/
def payload {P : Type} (n : ℕ) (c : NativePrefixCodec.Codec P) (zero : P) (x : Input) :=
  (HayateFixedBytes.strip n c x).getD zero

theorem payload_eq {P : Type} (n : ℕ) (pre : Input) (len : pre.length = n)
    (c : NativePrefixCodec.Codec P) (zero v : P) :
    payload n c zero (pre ++ c.encode v) = v := by
  rw [payload,HayateFixedBytes.complete n pre len]
  rfl

open HayateFixedBytes (tuple sextic)
open WhirProofBytes (word)

def extension (ctx : Digest) (round k : ℕ) : Codec (Fin (2^k) → Sextic) where
  encode i v := header (utf8 "WHE1") ctx round i (2^k) ++ array element v
  unique _ _ _ h := array_inj element_length element_inj (List.append_cancel_left h)
  fallback := 0
  recover := payload 88 (tuple sextic (2^k)) 0
  recovered i v := by
    apply payload_eq
    have tag : (utf8 "WHE1").length = 4 := by decide +kernel
    simp [header,List.length_append,littleEndian_length,tag]

def switching (ctx : Digest) (m : ℕ) : Codec (Fin m → Fin 1 → Raw) where
  encode i := plain ctx i
  unique i := plain_inj _ i _ _
  fallback := 0
  recover := payload (if m = 1 then 88 else 84) (tuple (tuple word 1) m) 0
  recovered i v := by
    unfold plain
    dsimp only
    apply payload_eq
    have one : (utf8 "WHB1").length = 4 := by decide +kernel
    have many : (utf8 "WHG1").length = 4 := by decide +kernel
    split <;> simp [header,List.length_append,littleEndian_length,one,many]

def column (ctx : Digest) (n : ℕ) : Codec (Fin n → Raw) where
  encode i v := utf8 "LWH1" ++ List.ofFn ctx ++ littleEndian 8 i ++ littleEndian 8 n ++ array raw v
  unique _ _ _ h := array_inj raw_len raw_inj (List.append_cancel_left h)
  fallback := 0
  recover := payload 84 (tuple word n) 0
  recovered i v := by
    apply payload_eq
    have tag : (utf8 "LWH1").length = 4 := by decide +kernel
    simp [List.length_append,littleEndian_length,tag]

theorem extension_length (ctx : Digest) (round k i : ℕ) (v : Fin (2^k) → Sextic) :
    ((extension ctx round k).encode i v).length = 88 + 2^k*56 := by
  have tag : (utf8 "WHE1").length = 4 := by decide +kernel
  simp only [extension,header,List.length_append,List.length_ofFn,littleEndian_length,
    array_len _ element_length,tag]

theorem column_length (ctx : Digest) (n i : ℕ) (v : Fin n → Raw) :
    ((column ctx n).encode i v).length = 84 + n*8 := by
  have tag : (utf8 "LWH1").length = 4 := by decide +kernel
  simp only [column,List.length_append,List.length_ofFn,littleEndian_length,array_len _ raw_len,tag]

theorem switching_length (ctx : Digest) (m i : ℕ) (v : Fin m → Fin 1 → Raw) :
    ((switching ctx m).encode i v).length = (if m = 1 then 88 else 84) + m*8 := by
  have one : (utf8 "WHB1").length = 4 := by decide +kernel
  have many : (utf8 "WHG1").length = 4 := by decide +kernel
  simp only [switching,plain,header,List.length_append,array_len _ (array_len _ raw_len)]
  split <;> simp [List.length_append,littleEndian_length,one,many]

structure Tree where
  old : Cache
  root : Digest

structure Reply (P : Type) where
  values : ℕ → P
  aux : List Digest

variable {P : Type} (a : Tree) (e : Codec P) (b : ℕ)
    (final : Cache) (indices : List ℕ) (z : Reply P)

def Tree.data (i : ℕ) :=
  e.recover (WhirMultiProof.word (fun _ => id) [] a.old a.root b i)

def Tree.checked := WhirMultiProof.Verified e.encode z.values final a.root b indices z.aux

def Tree.changed := Collision a.old ∨ Adds a.old final (targets a.old a.root b)

theorem Tree.binding (ok : a.checked e b final indices z) (stable : ¬ a.changed b final)
    (i : ℕ) (hi : i ∈ indices) : a.data e b i = z.values i := by
  obtain ⟨fresh,same⟩ := not_or.mp stable
  have safe : WhirMultiProof.Safe a.old final a.root b := ⟨fresh,same⟩
  obtain ⟨leaves,hl,hc⟩ := ok
  rw [WhirMultiProof.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have lt := hc.1.2.2.2.2 i hi
  obtain ⟨d,hd,mem⟩ := WhirMultiProof.hashed e.encode z.values hl i hi
  have label : WhirMultiProof.frozen a.old a.root b b i = d :=
    WhirMultiProof.descend safe (by omega) hc.2 _ mem lt
  have hit := WhirMultiProof.target_mem (old := a.old) (root := a.root)
    (depth := b) (le_refl b) lt
  rw [label] at hit
  rw [Tree.data,WhirMultiProof.word,label,WhirMultiProof.resolve_eq safe
    Function.injective_id [] (e.encode i (z.values i)) hit hd,e.recovered]

theorem Tree.target_limit (small : b ≤ 21) :
    (targets a.old a.root b).card ≤ 2^22-1 :=
  (WhirMultiProof.target_bound _ _ _).trans
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ small)) 1)

end
end FormalProof4FHE.HasteBoots.HayateLeaves
