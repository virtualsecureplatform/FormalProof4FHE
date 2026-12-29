module
public import FormalProof4FHE.HasteBoots.HayateAffine

@[expose] public section
/-!
# From the public switching layout to the digit and extraction equations

Each gate has thirteen digit rows, one increment and twelve borrows.
The shared key has thirteen further rows. The two halves are read
at distinct addresses for the lookup, the input test and the NTT.
Only the output coordinates selected by sample extraction are used.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyMap

open HayateRadix (F p)
open HayateLocations (keyCount keyDigit coordinate increment)
open HayateRouting (native)
open HayateMapping (switchingDigits)
open HayateAffine (Expr Public variableAt literal transform eval agrees)
open HayateTransform (ntt mask Index Pair)
open HayateBundles (Tuple)
open HayateRegistry (Registry)
open HayateMatrix (Source)
open HayateHadamard (Data)
open HayateNative (Product)
open NativeKeySwitch (zeroIndex)
open Protocol13NoPowSecurity (GoldPbsInstance GoldPbsOutput)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {k g e : ℕ}

abbrev Term (k : ℕ) := Expr (keyCount k) 11

def digit (gate : Fin k) (b : Bool) (h : Fin 13) (i : Index) : Term k :=
  variableAt (keyDigit gate h) (coordinate b i)

def value (gate : Fin k) (b : Bool) (i : Index) : Term k :=
  variableAt (increment gate) (coordinate b i)

def reconstructed (gate : Fin k) (b : Bool) (i : Index) : Term k :=
  ∑ h : Fin 13, ((32 : ℕ) : F)^h.val • digit gate b h i

def pair (gate : Fin k) (u : Tuple (keyCount k)) : Pair :=
  fun b i => HayateBase.rows 11 u (increment gate) (coordinate b i).val

theorem join (gate : Fin k) (u : Tuple (keyCount k)) (b : Bool) (i : Index) :
    eval 11 u (reconstructed gate b i) = mask (switchingDigits gate u b) i := by
  simp only [reconstructed,map_sum,map_smul,digit,HayateAffine.read,smul_eq_mul,
    mask,HayateRadix.join,switchingDigits]

variable {gate : Fin (k+1)} {pub : Public (keyCount (k+1))}
    {s : Registry (keyCount (k+1)) 11 g 12 (10+e)}
    {m : Data (keyCount (k+1)) 11 7 13 k}
    {inp : Source (keyCount (k+1)) 11 8} {ext : Product (keyCount (k+1)) 11 7}
    {st : GoldPbsInstance} {acc : Pair} {out : GoldPbsOutput}

structure Layout (pub : Public (keyCount (k+1))) (m : Data (keyCount (k+1)) 11 7 13 k)
    (s : Registry (keyCount (k+1)) 11 g 12 (10+e)) (inp : Source (keyCount (k+1)) 11 8)
    (ext : Product (keyCount (k+1)) 11 7) (gate : Fin (k+1))
    (st : GoldPbsInstance) (acc : Pair) (out : GoldPbsOutput) : Prop where
  digits : HayateMapping.Switch gate s
  input : ∀ b i, HayateAffine.zero pub inp (reconstructed gate b i) (literal (-acc false i))
  product : ∀ b i, HayateAffine.sum pub m gate
    (fun j => transform (digit gate b j) i)
    (fun j => literal (ntt (st.key.switching j b) i)) (transform (value gate b) i)
  constant : HayateAffine.product pub ext (value gate false zeroIndex) (literal 1)
    (literal (out.mask 0))
  other : ∀ (i : Fin 728) (_ : i.val ≠ 0), HayateAffine.product pub ext
    (value gate false ⟨1024-i.val,by omega⟩) (literal 1) (literal (-out.mask i))
  body : HayateAffine.product pub ext (value gate true zeroIndex) (literal 1)
    (literal (out.body - acc true zeroIndex - ((p/8 : ℕ) : F)))

theorem registered (layout : Layout pub m s inp ext gate st acc out)
    (addr : s.layout = HayateStack.switching e) (size : k+1 ≤ 2^e)
    {u : Tuple (keyCount (k+1))} (base : native 11 u) (key : agrees 11 u pub) :
    HayateSwitch.Registered m s.data inp ext u gate st acc out := by
  refine ⟨switchingDigits gate u,pair gate u,layout.digits.read addr size base,?_,?_,?_⟩
  · intro b i
    simpa only [join,HayateAffine.const] using (layout.input b i).atRow key
  · intro b i
    have row := (layout.product b i).atRow key
    simp only [HayateAffine.eval_transform,HayateAffine.const,digit,value,HayateAffine.read] at row
    exact row
  constructor
  · simpa only [HayateAffine.const,value,HayateAffine.read,pair] using layout.constant.atRow key
  · intro i hi
    simpa only [HayateAffine.const,value,HayateAffine.read,pair] using (layout.other i hi).atRow key
  simpa only [HayateAffine.const,value,HayateAffine.read,pair] using layout.body.atRow key

end
end FormalProof4FHE.HasteBoots.HayateKeyMap
