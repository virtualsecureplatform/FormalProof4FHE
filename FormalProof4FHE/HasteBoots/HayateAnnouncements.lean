module
public import FormalProof4FHE.HasteBoots.HayateStageMessages
public import FormalProof4FHE.HasteBoots.HayatePublicLayout

@[expose] public section
/-!
# Public layout and opening messages for both authenticated roles

A header fixes the initial layout and commitments. The body
contains the sparse request shape and the messages visible at
this slot, in particular the preceding extension roots. Neither
part includes a candidate list, a partial hash table, a Merkle
path or an opened leaf.
-/
namespace FormalProof4FHE.HasteBoots.HayateAnnouncements

open NativeRootMessage (Digest)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateSumcheck (Messages)
open HayateBundles (Matrix)
open HayateWhirMessages (rotation switching)
open HayateOpeningScript (Replies)
open HayateOpeningMessages (lift plain)
open HayateStageMessages (published)
open HayateBatchFold (Requests)
open HayateStagePrefix (Size)
open HayateInitial (Source)
open HayateTables (Layout)
open HayateAuthenticated (Main Key)
open HayateRebase (pool)
open HayateEta (beta)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 26000

variable {b r k : ℕ} {mode : Bool} {prof : Protocol16BlowupProfile}

abbrev Header := Σ n, Layout n

def header (s : Source mode b r) : Header := ⟨s.count,HayatePublicLayout.shape s.layout⟩

def initial (s : Source mode b r) (db : Cache) : Matrix (2^b) r :=
  fun i => s.layout.frozen (fun _ => db) b (i.cast s.size.symm)

theorem fixed (s t : Source mode b r) (e : header s = header t) :
    initial s = initial t := by
  rcases s with ⟨_,_,a,_,ha,_⟩
  rcases t with ⟨_,_,c,_,hc,_⟩
  obtain ⟨rfl,h⟩ := Sigma.mk.inj e
  funext db i
  exact HayatePublicLayout.transport a c ha hc (eq_of_heq h) db i b

abbrev Next (A : Type) := Option Digest × Option K × Option A
abbrev Last (k : ℕ) := Messages k × Option (Fin 64 → K)
abbrev Lift (r : ℕ) :=
  Option (Replies r) × Option (Next (Messages 4 × Next (Messages 4 × Next (Last 4))))
abbrev Plain := Option (Next (Messages 3 × Next (Last 2)))
abbrev Body (d r : ℕ) (A : Type) :=
  Σ z : Size, (Requests K z.stages z.terms r z.queries z.width × (Fin d → K × K)) ×
    Option ((Fin r → K) × A)

def main (m : Main prof r) (i : ℕ) : Body 18 r (Lift r) :=
  ⟨m.size,published m.batch (lift m.replies m.y m.tail) i⟩

def key (v : Key prof k) (i : ℕ) : Body 11 (26*k+13) Plain :=
  ⟨v.size,published v.batch (plain v.y v.tail) i⟩

def first (m : Main prof r) (db : Cache) : (HayateStagePrefix.main prof r).Packet :=
  ⟨m.size,initial m.source db,m.batch,m.replies,m.y,rotation prof db m.inner m.tail⟩

def second (small : k ≤ 1024) (v : Key prof k) (db : Cache) :
    (HayateStagePrefix.key prof small).Packet :=
  ⟨v.size,initial v.source db,v.batch,v.y,switching prof db v.source.layout.ctx v.tail⟩

theorem main_pool (m m' : Main prof r) (e : header m.source = header m'.source) (db : Cache) :
    pool ((HayateStagePrefix.main prof r).stage (first m db)) =
      pool ((HayateStagePrefix.main prof r).stage (first m' db)) := by
  simp only [pool,first,HayateStagePrefix.main,HayateStagePrefix.Main.stage,
    HayateStage.main,fixed _ _ e]

theorem key_pool (small : k ≤ 1024) (v v' : Key prof k)
    (e : header v.source = header v'.source) (db : Cache) :
    pool ((HayateStagePrefix.key prof small).stage (second small v db)) =
      pool ((HayateStagePrefix.key prof small).stage (second small v' db)) := by
  simp only [pool,second,HayateStagePrefix.key,HayateStagePrefix.Key.stage,
    HayateStage.key,fixed _ _ e]

theorem main_view (m m' : Main prof r) (e : header m.source = header m'.source) (db : Cache)
    (l : List Tape) (eq : main m l.length = main m' l.length) :
    (HayateStagePrefix.main prof r).guide.view (first m db) l =
      (HayateStagePrefix.main prof r).guide.view (first m' db) l := by
  cases m
  cases m'
  obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
  simp only [first,HayateStagePrefix.main,HayateGuide.Guide.family,fixed _ _ e]
  exact congrArg (Sigma.mk _) (HayateStageMessages.main prof db _ (ctx := 0) (ctx' := 0)
    _ (eq_of_heq h))

theorem key_view (small : k ≤ 1024) (v v' : Key prof k)
    (e : header v.source = header v'.source) (db : Cache)
    (l : List Tape) (eq : key v l.length = key v' l.length) :
    (HayateStagePrefix.key prof small).guide.view (second small v db) l =
      (HayateStagePrefix.key prof small).guide.view (second small v' db) l := by
  rcases v with ⟨a,_,z,u,x,p⟩
  rcases v' with ⟨b,_,z',v,y,q⟩
  obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
  simp only [second,HayateStagePrefix.key,HayateGuide.Guide.family]
  rw [fixed a b e]
  apply congrArg (Sigma.mk z)
  exact HayateStageMessages.key prof db small (initial b db) b.layout.ctx (a := u) (b := v)
    (x := x) (y := y) (p := p) (p' := q) (size := z) l (eq_of_heq h)

end
end FormalProof4FHE.HasteBoots.HayateAnnouncements
