module
public import FormalProof4FHE.HasteBoots.HayateJointCommitScope
public import FormalProof4FHE.HasteBoots.HayateJointPrepared

@[expose] public section
/-! Read the projected word using only publicly announced slot
commitments. The future table commitments need not be known. The
public ordering and the group counts still fix every physical row. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign NativeFields
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateDatabase (cache)
open Wire.Replay.Honest (Stored tree root)
open HayateGoldSix (K)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {d : Memory X}
    {a : Setup} {i : Fin 6} {t cap r : ℕ} {H : Hash}

namespace Early.Preview
open WhirMultiProof (Cache Collision)
open HayateDatabase (Probe)
open Directory (describes)
variable {p : Preview t} {b : Registry} {l : Layout r}
    {u : Tables t} {ok : WhirTableSlots.Valid u cap} {fit : cap < 2^64}

def names (p : Preview t) (b : Registry) (u : Tables t) :=
  ∀ j, ∃ x k, Bound b (p.digest j) x k ∧
    describes x ((p.slot j).getD k) u.ctx (u.desc j) (u.rows j)

def explains (p : Preview t) (b : Registry) (l : Layout r) :=
  ∃ (u : Tables t) (cap : ℕ) (ok : WhirTableSlots.Valid u cap),
    p.names b u ∧ Seed.result u ok = ⟨r,l⟩

theorem determined {v : Tables t} {m : ℕ} (ok : WhirTableSlots.Valid u cap)
    (ok' : WhirTableSlots.Valid v m) (h : p.names b u) (f : p.names b v) :
    Seed.result u ok = Seed.result v ok' := by
  have same (j : Fin t) : u.ctx = v.ctx ∧ u.desc j = v.desc j ∧ u.rows j = v.rows j := by
    obtain ⟨x,k,hx,dx⟩ := h j
    obtain ⟨y,s,hy,dy⟩ := f j
    obtain ⟨rfl,rfl⟩ := hx.unique hy
    exact dx.inject dy
  have desc := funext fun j => (same j).2.1
  have rows := funext fun j => (same j).2.2
  cases u; cases v
  dsimp only at desc rows
  subst_vars
  rfl

theorem unique {l' : Layout r} (h : p.explains b l) (f : p.explains b l') : l = l' := by
  obtain ⟨u,_,ok,x,e⟩ := h
  obtain ⟨v,_,ok',y,g⟩ := f
  exact eq_of_heq (Sigma.mk.inj (e.symm.trans ((determined ok ok' x y).trans g))).2

theorem few (h : p.explains b l) (cap : r ≤ 1024) : t ≤ 1024 := by
  obtain ⟨u,_,ok,_,e⟩ := h
  have eq : (∑ j, u.rows j) = r := congrArg Sigma.fst e
  have le := sum_le_sum (s := univ) fun j _ => (show 1 ≤ u.rows j from (ok.sizes j).1)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,eq] at le
  omega

theorem retain (h : p.explains b l) (small : t ≤ 1024) (cap : r ≤ 1024)
    (depth : FirstDepth i) :
    let b' := b.cut ((p.watch small).keys b.cache)
    p.explains b' l ∧ l.source i b'.cache = l.source i b.cache := by
  obtain ⟨u,m,ok,f,e⟩ := h
  unfold Seed.result at e
  obtain ⟨rfl,z⟩ := Sigma.mk.inj e
  obtain rfl := eq_of_heq z
  refine ⟨⟨u,m,ok,?_,rfl⟩,grove_read cap depth ?_⟩
  · intro j
    obtain ⟨x,k,hx,dx⟩ := f j
    exact ⟨x,k,(Early.kept hx (p.contains small j _)).1,dx⟩
  · intro d hd
    obtain ⟨g,_,mem⟩ := mem_biUnion.mp hd
    obtain ⟨x,k,hx,dx⟩ := f (Directory.rep u g)
    have same : x.tree = (Directory.layout u ok).root g := dx.2.1
    have sub := (Early.kept hx (p.contains small _ _)).2
    rw [same] at sub
    exact sub mem

def decode (p : Preview t) (rest : SetupTail) (i : Fin 6) (r : ℕ) (c : Cache) :
    Option (Word i r) :=
  if free : ¬ Collision c then
    if h : ∃ l : Layout r, p.explains (Registry.fromCache rest c free) l then
      some (h.choose.source i c) else none
  else none

def probe (p : Preview t) (small : t ≤ 1024) (rest : SetupTail) (i : Fin 6) (r : ℕ) :
    Probe (Option (Word i r)) (2^32) :=
  (p.watch small).probe.map (p.decode rest i r)

theorem recover (h : p.explains b l) (small : t ≤ 1024) (cap : r ≤ 1024)
    (depth : FirstDepth i) :
    (p.probe small b.rest i r).read b.cache = some (l.source i b.cache) := by
  let s := (p.watch small).keys b.cache
  obtain ⟨k,e⟩ := retain h small cap depth
  have ex : ∃ l : Layout r, p.explains (b.cut s) l := ⟨l,k⟩
  change p.decode b.rest i r (restrictTo b.cache s) = _
  rw [decode,dite_eq_left (restricted_free s b.unique)]
  split
  · next hx =>
      rw [unique hx.choose_spec k]
      exact congrArg some e
  · next hx => exact False.elim (hx ex)

end Early.Preview

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
