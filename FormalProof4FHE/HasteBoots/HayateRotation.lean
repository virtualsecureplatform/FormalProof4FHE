module
public import FormalProof4FHE.HasteBoots.HayateGate

@[expose] public section
/-!
# Binding the blind rotation to the public endpoints

The fused layout reads two endpoint residuals and the ordinary
successor equations for the first 727 rows. This does not constrain
the proof to a particular representation of the cyclic corrections
in the other rows. The prefix layout obtains the final accumulator
from the single sum over all 1024 rows, using the padded key slots.
-/
namespace FormalProof4FHE.HasteBoots.HayateRotation

open HayateGate HayateTransform HayateProjection
open HayateBundles (Tuple)
open HayateMatrix (Source)
open HayateHadamard (Data)
open HayateNative (FusedGate Product)
open Protocol13NoPowSecurity (GoldPbsInstance)
open Protocol17PrefixAndVfheSecurity (virtualPrefixAcc prefixAcc_chain_unique_and_padded_vanish)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {r t g n k : ℕ} {u : Tuple r} {gate : Fin (g+1)}
    {m : Data r 18 17 16 g} {s : HayateGkr.Data (Tuple r) 17 n}
    {st : GoldPbsInstance} {acc : Pair} {a : BlindRows}

/-- The three residuals read from the virtual CMux queries, restricted
    to the active equations needed to build a trace. -/
structure Endpoints (f : FusedGate r) (u : Tuple r) (st : GoldPbsInstance)
    (acc : Pair) (a : BlindRows) (x : Fin 728 → Pair) : Prop where
  first : ∀ b i, atZero (f.residual 0) u (x 0 b i) (start st b i)
  last : ∀ b i, atZero (f.residual 1) u
    ((x (Fin.last 727) + a.products (slot (Fin.last 727))) b i) (acc b i)
  advance : ∀ (j : Fin 727) b i, atZero (f.residual 2) u
    (x j.succ b i) ((x j.castSucc + a.products (slot j.castSucc)) b i)

theorem Endpoints.link {f : FusedGate r} {x : Fin 728 → Pair}
    (h : Endpoints f u st acc a x) (ok : ∀ i, zero (f.residual i) u) :
    (Fin.snoc x acc : States) 0 = start st ∧ a.moves (Fin.snoc x acc) := by
  constructor
  · change (Fin.snoc x acc : States) (0 : Fin 728).castSucc = _
    rw [Fin.snoc_castSucc]
    exact funext fun b => funext fun i => (h.first b i).equal (ok 0)
  · intro i
    rw [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show (Fin.last 727).succ = Fin.last 728 by rfl,Fin.snoc_last]
      exact (funext fun b => funext fun l => (h.last b l).equal (ok 1)).symm
    · rw [Fin.succ_castSucc,Fin.snoc_castSucc]
      exact funext fun b => funext fun l => (h.advance j b l).equal (ok 2)

def FusedMap (m : Data r 18 17 16 g) (s : HayateGkr.Data (Tuple r) 17 n)
    (f : FusedGate r) (u : Tuple r) (gate : Fin (g+1)) (st : GoldPbsInstance) (acc : Pair) :=
  ∃ (a : BlindRows) (x : Round → Pair), Main m s u gate st a ∧ Endpoints f u st acc a x ∧
    ∀ i, Fused f.mono u (plan st i) (x i) (diff (a.digits i))

theorem fused {f : FusedGate r} (reg : FusedMap m s f u gate st acc) (hm : m.valid u)
    (hs : s.valid u) (ok : ∀ i, zero (f.residual i) u) (pass : good f.mono u) :
    blind st acc := by
  obtain ⟨a,x,main,ep,mul⟩ := reg
  obtain ⟨first,link⟩ := ep.link ok
  apply a.recover st acc (Fin.snoc x acc) first (Fin.snoc_last _ _) link _ (main.read hm hs)
  intro i
  rw [Fin.snoc_castSucc]
  exact (mul i).rotate pass

def path (st : GoldPbsInstance) (a : BlindRows) : States :=
  fun i => virtualPrefixAcc (start st) a.products ⟨i.val,by omega⟩

def FinalSum (f : Source r 18 8) (u : Tuple r) (st : GoldPbsInstance) (acc : Pair)
    (a : BlindRows) :=
  ∀ b i, atZero f u ((∑ j, a.products j) b i) ((acc-start st) b i)

theorem prefix_link {f : Source r 18 8} (reg : FinalSum f u st acc a)
    (kp : PaddedKeys m u gate a) (hm : m.valid u) (ok : zero f u) :
    path st a 0 = start st ∧ path st a (Fin.last 728) = acc ∧ a.moves (path st a) := by
  have sum : ∑ j, a.products j = acc-start st :=
    funext fun b => funext fun i => (reg b i).equal ok
  obtain ⟨h0,step,hend,_⟩ := prefixAcc_chain_unique_and_padded_vanish
    (M := 1024) (R_active := 728) (by decide) (by decide)
    (start st) acc a.products 0 0 (kp.zero hm) (fun _ _ => rfl) sum
  exact ⟨h0,hend,fun i => step i.val (by omega)⟩

def PrefixMap (m : Data r 18 17 16 g) (s : HayateGkr.Data (Tuple r) 17 n)
    (mul : Product r 18 t) (fin : Source r 18 8)
    (u : Tuple r) (gate : Fin (g+1)) (st : GoldPbsInstance) (acc : Pair) :=
  ∃ a : BlindRows, Main m s u gate st a ∧ PaddedKeys m u gate a ∧ FinalSum fin u st acc a ∧
    ∀ i, Prefix mul u (plan st i) (path st a i.castSucc) (diff (a.digits i))

theorem prefixed {mul : Product r 18 t} {fin : Source r 18 8}
    (reg : PrefixMap m s mul fin u gate st acc) (hm : m.valid u)
    (hs : s.valid u) (pass : good mul u) (ok : zero fin u) : blind st acc := by
  obtain ⟨a,main,pad,link,rotation⟩ := reg
  obtain ⟨first,last,moves⟩ := prefix_link link pad hm ok
  exact a.recover st acc _ first last moves (fun i => (rotation i).rotate pass) (main.read hm hs)

end
end FormalProof4FHE.HasteBoots.HayateRotation
