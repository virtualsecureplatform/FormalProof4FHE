module
public import FormalProof4FHE.HasteBoots.HayateGate

@[expose] public section
/-!
# The switching handoff and partial extraction mask

The switching input contains the negative mask twice. A private row
has two independently supplied halves. The two reconstructions
and their canonical digit checks force the halves to agree.
The output mask reads the constant coefficient, then the negated
coefficients at N-i. Only the body at zero is exposed, with the
public q/8 bias subtracted from its target.
-/
namespace FormalProof4FHE.HasteBoots.HayateSwitch

open HayateRadix (F p)
open HayateGate HayateTransform HayateProjection
open HayateBundles (Tuple)
open HayateMatrix (Source)
open HayateHadamard (Data)
open HayateNative (Product)
open Protocol13NoPowSecurity (GoldPbsInstance GoldPbsOutput)
open NativeKeySwitch (zeroIndex)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {r g n : ℕ} {u : Tuple r} {gate : Fin (g+1)}
    {m : Data r 11 7 13 g} {s : HayateGkr.Data (Tuple r) 12 n}
    {st : GoldPbsInstance} {acc z : Pair} {out : GoldPbsOutput}
    {inp : Source r 11 8} {ext : Product r 11 7}

structure Selected (ext : Product r 11 7) (u : Tuple r) (acc z : Pair)
    (out : GoldPbsOutput) : Prop where
  constant : atProduct ext u (z false zeroIndex) 1 (out.mask 0)
  other : ∀ (i : Fin 728) (_ : i.val ≠ 0),
    atProduct ext u (z false ⟨1024-i.val,by omega⟩) 1 (-out.mask i)
  body : atProduct ext u (z true zeroIndex) 1
    (out.body - acc true zeroIndex - ((p/8 : ℕ) : F))

theorem Selected.extract (h : Selected ext u acc z out) (pass : good ext u) :
    CanonicalKeySwitch.Extraction (by decide) (NativePBS.bias acc) z out := by
  constructor
  · intro i
    split
    · rename_i hi
      have eq : i = 0 := Fin.ext hi
      rw [eq]
      simpa only [mul_one] using h.constant.mul pass
    · rename_i hi
      simpa only [mul_one] using (h.other i hi).mul pass
  · have he := h.body.mul pass
    rw [mul_one] at he
    change z true zeroIndex = out.body - (acc true zeroIndex + ((p/8 : ℕ) : F))
    rw [he,sub_add_eq_sub_sub]

/-- Read the two committed digit halves separately. -/
def halvesProduct (m : Data r 11 7 13 g) (u : Tuple r) (gate : Fin (g+1))
    (key : Key) (a : Bool → Digits) (z : Pair) :=
  ∀ b i, atSum m u gate (fun j => ntt (a b j) i) (fun j => ntt (key j b) i) (ntt (z b) i)

theorem uniqueDigits {a : Bool → Digits} (digits : ∀ b, KeyDigits s u (a b))
    (join : ∀ b i, atZero inp u (mask (a b) i) (-acc false i))
    (hs : s.valid u) (ok : zero inp u) (b : Bool) (j : Fin 13) :
    a b j = NativeBlindRotation.digit 5 j (-(acc false)) := by
  have eq : mask (a b) = -(acc false) := funext fun i => (join b i).equal ok
  rw [← eq]
  exact ((digits b).decode hs j).symm

theorem duplicate {a : Bool → Digits} (digits : ∀ b, KeyDigits s u (a b))
    (join : ∀ b i, atZero inp u (mask (a b) i) (-acc false i))
    (hs : s.valid u) (ok : zero inp u) (b : Bool) : a b = a false :=
  funext fun j => (uniqueDigits digits join hs ok b j).trans
    (uniqueDigits digits join hs ok false j).symm

def Registered (m : Data r 11 7 13 g) (s : HayateGkr.Data (Tuple r) 12 n)
    (inp : Source r 11 8) (ext : Product r 11 7) (u : Tuple r) (gate : Fin (g+1))
    (st : GoldPbsInstance) (acc : Pair) (out : GoldPbsOutput) :=
  ∃ (a : Bool → Digits) (z : Pair), (∀ b, KeyDigits s u (a b)) ∧
    (∀ b i, atZero inp u (mask (a b) i) (-acc false i)) ∧
    halvesProduct m u gate st.key.switching a z ∧ Selected ext u acc z out

theorem recover (reg : Registered m s inp ext u gate st acc out) (hm : m.valid u)
    (hs : s.valid u) (ok : zero inp u) (pass : good ext u) : switched st acc out := by
  obtain ⟨a,z,digits,join,mult,sel⟩ := reg
  have h : mask (a false) = -((NativePBS.bias acc) false) :=
    funext fun i => (join false i).equal ok
  have common : Increment m u gate st.key.switching (a false) z := by
    intro b i
    have prod := mult b i
    rw [duplicate digits join hs ok b] at prod
    exact prod
  exact ⟨⟨z,NativeKeySwitch.initial (NativePBS.bias acc) + z⟩,
    CanonicalKeySwitch.valid_of_extraction _ _ _ _ _ _
      (common.coeff (digits false) hm hs h) rfl (sel.extract pass)⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch
