module
public import FormalProof4FHE.HasteBoots.HayateJointVectors

@[expose] public section
/-! Refine the vector dimension tests of Code::verify on the
directory supplied by verify_deferred. The outer check fixes the target
length to the sum of the physical table heights. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay PublicCoin HayateDesign NativeFields
open WhirMultiProof (Raw baseValue)
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Rust (Vec Round elems takeN)
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1024

namespace Vectors
variable {a : Setup} {i : Fin 6} {w : Fin 1024} {p q : Plan K}

open Rust (schedule terminal)
open Verifier (Packet P)

structure Claim (w : Fin 1024) where
  layout : Layout (w.val+1)
  key : Bytes
  point : List Sextic
  targets : List Sextic
  size : targets.length = w.val+1

def Opening.sparse (o : Opening) : Sparse := ⟨o.symbols.val.map Rust.canonical,o.siblings.val⟩

def empty : Opening := ⟨⟨[],by decide⟩,⟨[],by decide⟩⟩

theorem canonical (o : Opening) :
    o.sparse.symbols.map baseValue = o.symbols.val.map baseValue := by
  simp [Opening.sparse,List.map_map,Function.comp_def,Rust.preserved]

variable (i : Fin 6) (tail : Route q) (c : Claim w) (u : Authentication)

def preflight :=
  c.targets.length ≠ 0 ∧ c.point.length = (stage i).K.log2 ∧
  u.answers.val.length = (stage i).samples * c.targets.length ∧
  u.base.val.length = c.layout.groups ∧
  u.extensions.val.length = (schedule tail false).length ∧
  u.roots.val.length = (schedule tail false).length ∧
  u.finalTable.val.length = Rust.terminal tail ∧
  ∀ pair ∈ u.extensions.val.zip (schedule tail false), pair.1.sizes = pair.2

theorem safe_mul :
    (stage i).samples * c.targets.length < 2^64 := by
  have le : (stage i).samples ≤ 16 := by revert i; decide +kernel
  rw [c.size]
  exact (Nat.mul_le_mul le w.isLt).trans_lt (by decide)

theorem preflight_iff :
    preflight i tail c u ↔ c.point.length = (stage i).K.log2 ∧
      u.answers.val.length = (stage i).samples * (w.val+1) ∧
      u.base.val.length = c.layout.groups ∧
      u.roots.val.length = u.extensions.val.length ∧
      u.finalTable.val.length = Rust.terminal tail ∧
      u.extensions.val.map Round.sizes = schedule tail false := by
  rw [preflight,c.size,← Rust.zip_iff]
  constructor
  · rintro ⟨_,point,answers,base,ex,roots,final,h⟩
    exact ⟨point,answers,base,roots.trans ex.symm,final,ex,h⟩
  rintro ⟨point,answers,base,roots,final,ex,h⟩
  exact ⟨by omega,point,answers,base,ex,roots.trans ex,final,h⟩

def replies (t n : ℕ) (v : List Sextic) (j : Fin t) (k : Fin n) : K :=
  elems (t*n) v (finProdFinEquiv (j,k))

theorem order {t n : ℕ} {v : List Sextic} (h : v.length = t*n) :
    flat (replies t n v) = v.map value := by
  simp only [flat,replies,Prod.mk.eta,Equiv.apply_symm_apply]
  exact Rust.elems_order h

def base (g : Fin c.layout.groups) := (takeN _ empty u.base.val g).sparse

def packet : Packet i tail :=
  let x := u.extensions.val.headD Rust.empty
  ⟨w,c.layout,c.key,fun j => u.roots.val[j]?.getD 0,elems _ c.point,elems _ c.targets,
    replies _ _ u.answers.val,base c u,x.response q,x.polysAt q.d,
    Rust.body u.finalTable.val tail x u.extensions.val.tail⟩

theorem base_order (ok : preflight i tail c u) :
    List.ofFn (base c u) = u.base.val.map Opening.sparse := by
  have eq := congrArg (List.map Opening.sparse) (Rust.takeN_order empty ok.2.2.2.1)
  rw [List.map_ofFn] at eq
  exact eq

theorem answers (ok : preflight i tail c u) :
    List.ofFn (packet i tail c u).point = c.point.map value ∧
    List.ofFn (packet i tail c u).targets = c.targets.map value ∧
    flat (packet i tail c u).answers = u.answers.val.map value :=
  ⟨Rust.elems_order ok.2.1,Rust.elems_order c.size,order ((preflight_iff _ _ _ _).mp ok).2.1⟩

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
