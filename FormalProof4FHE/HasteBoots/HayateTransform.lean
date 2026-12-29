module
public import FormalProof4FHE.HasteBoots.HayateProjection

@[expose] public section
/-!
# The recovered scalar equations in the coefficient domain

This uses the checked native 2048th root of unity. Each product
registration exposes separate factors at an NTT index. The equalities
of the transforms are consequences of the packed equations. In
particular the two monomial protocols check different products.
-/
namespace FormalProof4FHE.HasteBoots.HayateTransform

open HayateRadix (F p)
open HayateBundles (Tuple)
open HayateHadamard (Data)
open HayateNative (Product)
open HayateProjection
open HayateComparison (Main Switch)
open NativeNTTRoots (goldilocksMain goldilocksMain_primitive)
open NativeBlindRotation (Poly Cipher digit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

abbrev Word := Poly p 1024
abbrev Pair := Cipher p 1024
abbrev Control := NativeBlindRotation.Control p 1024 8
abbrev Key := NativeKeySwitch.Key p 1024 13
abbrev Coeff := Bool → Fin 8 → Word
abbrev Digits := Fin 13 → Word
abbrev Index := Fin 1024

def ntt : Word →ₗ[F] Word := BlindRotationNTT.transform 10 goldilocksMain
def shift (e : ℕ) : Word := BlindRotationMonomial.powers 10 goldilocksMain e
def diff (a : Coeff) : Pair := fun b i => HayateRadix.join 256 fun j => a b j i
def mask (a : Digits) : Word := fun i => HayateRadix.join 32 fun j => a j i

variable {r d n t g : ℕ} {u : Tuple r} {gate : Fin (g+1)}

def MainDigits (s : HayateGkr.Data (Tuple r) 17 n) (u : Tuple r) (a : Coeff) :=
  ∀ b i, ∃ l flag, Main s u l (finTwoEquiv.symm b) (fun j => a b j i) flag

def KeyDigits (s : HayateGkr.Data (Tuple r) 12 n) (u : Tuple r) (a : Digits) :=
  ∀ i, ∃ l b, Switch s u l (fun j => a j i) b

theorem MainDigits.decode {s : HayateGkr.Data (Tuple r) 17 n} {a : Coeff}
    (h : MainDigits s u a) (ok : s.valid u) (b : Bool) (j : Fin 8) :
    digit 8 j (diff a b) = a b j := by
  funext i
  obtain ⟨_,_,hs⟩ := h b i
  exact (HayateRadix.bytes (hs.checks ok) j).symm

theorem KeyDigits.decode {s : HayateGkr.Data (Tuple r) 12 n} {a : Digits}
    (h : KeyDigits s u a) (ok : s.valid u) (j : Fin 13) :
    digit 5 j (mask a) = a j := by
  funext i
  obtain ⟨_,_,hs⟩ := h i
  exact (HayateRadix.key (hs.checks ok) j).symm

def External (m : Data r d t 16 g) (u : Tuple r) (gate : Fin (g+1))
    (c : Control) (a : Coeff) (z : Pair) :=
  ∀ b i, atDouble m u gate (fun h j => ntt (a h j) i)
    (fun h j => ntt (c h j b) i) (ntt (z b) i)

def Increment (m : Data r d t 13 g) (u : Tuple r) (gate : Fin (g+1))
    (c : Key) (a : Digits) (z : Pair) :=
  ∀ b i, atSum m u gate (fun j => ntt (a j) i)
    (fun j => ntt (c j b) i) (ntt (z b) i)

theorem External.coeff {m : Data r d t 16 g} {c : Control} {a : Coeff} {z : Pair}
    {s : HayateGkr.Data (Tuple r) 17 n} (h : External m u gate c a z)
    (hd : MainDigits s u a) (ok : m.valid u) (hk : s.valid u) :
    z = NativeBlindRotation.externalProduct 8 c (diff a) := by
  apply BlindRotationNTT.externalProduct_of_pointwise 10 goldilocksMain goldilocksMain_primitive
  intro b
  funext i
  simp only [hd.decode hk,Finset.sum_apply,Pi.mul_apply]
  exact (h b i).sum ok

theorem Increment.coeff {m : Data r d t 13 g} {c : Key} {a : Digits} {z acc : Pair}
    {s : HayateGkr.Data (Tuple r) 12 n} (h : Increment m u gate c a z)
    (hd : KeyDigits s u a) (ok : m.valid u) (hk : s.valid u)
    (join : mask a = -(acc false)) :
    z = CanonicalKeySwitch.increment 5 c (acc false) := by
  funext b
  apply BlindRotationNTT.transform_injective 10 goldilocksMain goldilocksMain_primitive
  rw [CanonicalKeySwitch.increment_transform goldilocksMain goldilocksMain_primitive,← join]
  funext i
  simp only [hd.decode hk,Finset.sum_apply,Pi.mul_apply]
  exact (h b i).sum ok

/-- The virtual CMux checks the transformed input plus its difference. -/
def Fused (m : Product r d n) (u : Tuple r) (e : ℕ) (x y : Pair) :=
  ∀ b i, atProduct m u (ntt (x b) i) (shift e i) (ntt (x b) i + ntt (y b) i)

/-- The prefix version instead subtracts one from the public multiplier. -/
def Prefix (m : Product r d n) (u : Tuple r) (e : ℕ) (x y : Pair) :=
  ∀ b i, atProduct m u (ntt (x b) i) (shift e i - 1) (ntt (y b) i)

def Rotated (e : ℕ) (x y : Pair) :=
  x+y = fun b => NativeBlindRotation.rotate e (x b)

theorem Fused.rotate {m : Product r d n} {e : ℕ} {x y : Pair}
    (h : Fused m u e x y) (ok : good m u) : Rotated e x y := by
  funext b
  apply BlindRotationMonomial.rotate_of_pointwise 10 goldilocksMain goldilocksMain_primitive
  rw [Pi.add_apply,map_add]
  funext i
  exact ((h b i).mul ok).symm

theorem Prefix.rotate {m : Product r d n} {e : ℕ} {x y : Pair}
    (h : Prefix m u e x y) (ok : good m u) : Rotated e x y := by
  funext b
  apply BlindRotationMonomial.rotate_of_pointwise 10 goldilocksMain goldilocksMain_primitive
  rw [Pi.add_apply,map_add]
  funext i
  change ntt (x b) i + ntt (y b) i = ntt (x b) i * shift e i
  rw [← (h b i).mul ok]
  ring

end
end FormalProof4FHE.HasteBoots.HayateTransform
