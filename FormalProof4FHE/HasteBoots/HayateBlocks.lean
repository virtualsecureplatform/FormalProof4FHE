module
public import FormalProof4FHE.HasteBoots.HayateLeaves

@[expose] public section
/-!
# Received words for the native no-grinding openings

A row specifies its own group and slot. Its full word is determined
by the cache at commitment time. Its reply supplies the values for
the sorted, distinct positions. The hash checks share a final cache.
The first round has one position per leaf. It mixes lifted rows using
a coefficient vector, or switching rows using one sequence of powers.
-/
namespace FormalProof4FHE.HasteBoots.HayateBlocks

open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open WhirMultiProof (Raw Cache baseValue)
open HayateGoldSix (K)
open HayateLeaves (Tree Reply Codec column switching extension decode Sextic)
open HayateCandidates (Word)
open HayateBundles (Matrix)
open HayateBase (up)
open WhirCosetFold (Block)
open WhirAgreement (mix)
open WhirEtaAgreement (batch)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

variable {b k r : ℕ}

/-- The same interface for both first rounds and later extension rounds. -/
structure Access (b k : ℕ) where
  frozen : Word b k
  opened : ℕ → Block K k
  check : Cache → List ℕ → Prop
  loss : Cache → Prop
  agree : ∀ final indices, check final indices → ¬ loss final →
    ∀ i : Fin (2^b), i.val ∈ indices → frozen i = opened i.val

def later (b k : ℕ) (ctx : Digest) (round : ℕ) (a : Tree)
    (z : Reply (Fin (2^k) → Sextic)) : Access b k where
  frozen i j := decode (a.data (extension ctx round k) b i.val j)
  opened i j := decode (z.values i j)
  check final indices := a.checked (extension ctx round k) b final indices z
  loss := a.changed b
  agree final indices ok stable i hi := by rw [a.binding _ _ final indices z ok stable i.val hi]

/-- With one coefficient per member, both base-field encodings use
    the same payload type after inserting the singleton block index. -/
def base (lift : Bool) (ctx : Digest) (m : ℕ) : Codec (Fin m → Raw) :=
  if lift then column ctx m else
    { encode := fun i x => (switching ctx m).encode i (fun j _ => x j)
      unique := by
        intro i x y h
        have eq := (switching ctx m).unique i h
        exact funext (fun j => congrFun (congrFun eq j) 0)
      fallback := 0
      recover := fun bytes j => (switching ctx m).recover bytes j 0
      recovered := by
        intro i x
        rw [(switching ctx m).recovered] }

structure Row where
  tree : Tree
  arity : ℕ
  slot : Fin arity
  reply : Reply (Fin arity → Raw)

variable (lift : Bool) (ctx : Digest) (v : Fin r → Row)

def source (b : ℕ) (i : Fin r) (j : Fin (2^b)) : Goldilocks :=
  let a := v i
  baseValue (a.tree.data (base lift ctx a.arity) b j.val a.slot)

def matrix (b : ℕ) : Matrix (2^b) r := fun i j => up (source lift ctx v b i j)

def supplied (j : ℕ) (i : Fin r) : K :=
  up (baseValue ((v i).reply.values j (v i).slot))

def checked (b : ℕ) (final : Cache) (indices : List ℕ) :=
  ∀ i, let a := v i
       a.tree.checked (base lift ctx a.arity) b final indices a.reply

def changed (b : ℕ) (final : Cache) := ∃ i, (v i).tree.changed b final

theorem reading {final : Cache} {indices : List ℕ} (ok : checked lift ctx v b final indices)
    (stable : ¬ changed v b final) (j : Fin (2^b)) (hj : j.val ∈ indices) (i : Fin r) :
    matrix lift ctx v b i j = supplied v j.val i := by
  have h := (v i).tree.binding (base lift ctx (v i).arity) _ _ _ _ (ok i)
    (fun bad => stable ⟨i,bad⟩) j.val hj
  simp only [matrix,source,supplied,h]

theorem singleton (i : Fin (2^b)) (j : Fin (2^0)) :
    WhirFoldTransfer.layout b 0 (i,j) = i := by
  apply Fin.ext
  change j.val + 2^0 * i.val = i.val
  simp

def lifted (b : ℕ) (coeff : Fin r → K) : Access b 0 where
  frozen := HayateFront.expand (mix (matrix true ctx v b) coeff)
  opened j _ := ∑ i, coeff i * supplied v j i
  check := checked true ctx v b
  loss := changed v b
  agree final indices ok stable j hj := by
    funext lane
    simp only [HayateFront.expand,singleton,mix,LinearMap.coe_mk,AddHom.coe_mk,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,reading true ctx v ok stable j hj]

def key (v : Fin (r+1) → Row) (b : ℕ) (eta : K) : Access b 0 where
  frozen := HayateFront.expand (batch (matrix false ctx v b) eta)
  opened j _ := ∑ i, eta^(i : Fin (r+1)).val * supplied v j i
  check := checked false ctx v b
  loss := changed v b
  agree final indices ok stable j hj := by
    funext lane
    simp only [HayateFront.expand,singleton,batch,WhirAuxLinear.combine,
      reading false ctx v ok stable j hj]

theorem overBase {d : ℕ} {agr : ℚ} (p : HayateFold.Params b 0 d agr) :
    HayateBase.overBase (HayateBundles.Code.fromParams p) (matrix lift ctx v b) :=
  HayateBase.initial p (source lift ctx v b)

end
end FormalProof4FHE.HasteBoots.HayateBlocks
