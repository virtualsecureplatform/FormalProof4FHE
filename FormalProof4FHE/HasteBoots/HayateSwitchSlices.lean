module
public import FormalProof4FHE.HasteBoots.HayateSwitchBincode

@[expose] public section
/-! Decode the raw Vec elements in the verifier's order. Simplify
the single-subtraction Goldilocks canonicalizer, including raw words at
or above the modulus. Target rows are in little-endian bit order. Within
a point's reply the row varies fastest. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}

open WhirMultiProof (baseValue)
open NativeFields (goldilocksModulus)
variable {d t : ℕ}


def canonical (x : Raw) := gold (baseValue x)

theorem subtract (x : Raw) : (canonical x).val =
    if x.val ≥ goldilocksModulus then x.val - goldilocksModulus else x.val := by
  change (x.val : ZMod goldilocksModulus).val = _
  rw [ZMod.val_natCast]
  split
  · rename_i h
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt]
    have : x.val < 2 * goldilocksModulus :=
      x.isLt.trans_le (by decide +kernel)
    omega
  · exact Nat.mod_eq_of_lt (by omega)

theorem preserved (x : Raw) : baseValue (canonical x) = baseValue x := gold_eq _

theorem coordinates (x : Sextic) : sextic (value x) = fun i => canonical (x i) := by
  funext i
  simp only [Wire.sextic,value,LinearEquiv.apply_symm_apply,canonical]

def Round.opening (r : Round) : Sparse := ⟨r.symbols.val.map canonical,r.siblings.val⟩

theorem symbols (r : Round) :
    r.opening.symbols.map baseValue = r.symbols.val.map baseValue := by
  simp [Round.opening,List.map_map,Function.comp_def,preserved]

def takeN {X : Type} (n : ℕ) (x : X) (xs : List X) (i : Fin n) := xs[i.val]?.getD x

theorem takeN_order {X : Type} (x : X) {xs : List X} (h : xs.length = n) :
    List.ofFn (takeN n x xs) = xs := by
  subst n
  rw [show takeN xs.length x xs = xs.get from ?_,List.ofFn_get]
  funext i
  simp [takeN,i.isLt]

def elems (n : ℕ) (v : List Sextic) := takeN n (0 : K) (v.map value)

theorem elems_order {v : List Sextic} (h : v.length = n) :
    List.ofFn (elems n v) = v.map value :=
  takeN_order _ (by rw [List.length_map,h])

def targets (d : ℕ) (v : List Sextic) (r : Bits d) : K :=
  elems (2^d) v ((bitIndex d).symm r)

theorem target_order {v : List Sextic} (h : v.length = 2^d) :
    targetsOrder (targets d v) = v.map value := by
  simp only [targetsOrder,targets,Equiv.symm_apply_apply]
  exact elems_order h

def replies (t d : ℕ) (v : List Sextic) (j : Fin t) (r : Bits d) : K :=
  elems (t*2^d) v (finProdFinEquiv (j,(bitIndex d).symm r))

theorem reply_order {v : List Sextic} (h : v.length = 2^d*t) :
    flatten (replies t d v) = v.map value := by
  simp only [flatten,replies,Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  exact elems_order (h.trans (Nat.mul_comm _ _))

def polynomial (x : Sextic × Sextic) : Poly2 K := (value x.1,value x.2)

def Round.polysAt (r : Round) (d : ℕ) := takeN d (0 : Poly2 K) (r.polys.val.map polynomial)

theorem polynomial_order (r : Round) (h : r.polys.val.length = d) :
    List.ofFn (r.polysAt d) = r.polys.val.map polynomial :=
  takeN_order _ (by rw [List.length_map,h])

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
