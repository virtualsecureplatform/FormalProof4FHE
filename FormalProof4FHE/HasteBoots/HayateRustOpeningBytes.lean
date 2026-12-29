module
public import FormalProof4FHE.HasteBoots.HayateRustVisibility
public import FormalProof4FHE.HasteBoots.HayateRustProof

@[expose] public section
/-!
# From the posted opening script to the native packet reader

The initial challenge and the row mixer carry no polynomial.
After the sparse variables, the lifted instance and its two DEEP
answers precede the row coefficients. The switching verifier uses a
single instance and one mixing challenge.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustVisibility

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open HayatePayload (Stream)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K)
open HayateMessageRead (Supplied)
open HayateOpeningScript (Replies)
open HayateReadRows (Plan Nested nested)
open WhirProofBytes (Index)
open HayateRustBatch (Pair)
open HayateRustProof (Switch)
open HayateSuffix (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

abbrev Tags (n : Nat) := (Fin n → Digest) × (Fin n → Index) × (Fin n → Index)

variable {d r g i : Nat} {p : Plan r} {xs : Stream} {prof : Protocol16BlowupProfile}
    {prior ms head tail : Script} {polys : Fin d → Pair}
    {values : Fin r → K} {replies : Replies r}

def initial (ps : Fin d → Pair) : Script :=
  [none,none] ++ array .sparse (fun j => (HayateReadBatch.poly j.val).encode (ps j))

theorem initial_size (ps : Fin d → Pair) : (initial ps).length = d+2 := by
  simp [initial,array]

theorem sparse (h : Seen xs [] i (initial polys)) :
    HayateReadBatch.Sent xs (HayateReadBatch.coeff ∘ polys) i := by
  intro j le
  have rest := h.right (by simp;omega)
  refine ⟨polys j,?_,rfl⟩
  have eq := rest.entry j (by simp;omega)
  simpa only [List.nil_append,count_skip,count_nil,Nat.zero_add] using! eq

theorem sparse_count (ps : Fin d → Pair) (t : Tag) (ne : Tag.sparse ≠ t) :
    count t ([] ++ initial ps) = 0 := by
  rw [List.nil_append,initial,count_join,count_skip,count_skip,count_nil,counted,
    ite_eq_right ne]

def liftHead (n : Nat) (a b c : Input) : Script :=
  [write .lift a,write .first b,write .second c] ++ List.replicate (n+1) none

def keyHead (a : Input) : Script := [write .plain a]

def InitialLift (ms : Script) (p : Plan r) (values : Fin r → K) (replies : Replies r) :=
  ∃ (data : Tags p.count) (a b c : Nested p.count) (u : p.Valid a) (v : p.Valid b) (z : p.Valid c),
    ms = liftHead r ((p.instanceCodec (nested p.fits)).encode (data,a))
      ((nested p.fits).encode b) ((nested p.fits).encode c) ∧
    p.flatten a u = values ∧ p.flatten b v = replies.first ∧ p.flatten c z = replies.second

def InitialKey (ms : Script) (p : Plan r) (size : p.count = r) (values : Fin r → K) :=
  ∃ (data : Tags p.count) (a : Fin p.count → Sextic),
    ms = keyHead ((p.instanceCodec
      (NativePrefixCodec.fixed HayateMessageBytes.extension p.count p.fits)).encode (data,a)) ∧
    p.decodePlain size a = values

theorem InitialLift.length (h : InitialLift ms p values replies) : ms.length = 2+(r+2) := by
  obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := h
  simp [liftHead]
  omega

theorem InitialKey.length {size : p.count = r} (h : InitialKey ms p size values) : ms.length = 1 := by
  obtain ⟨_,_,rfl,_⟩ := h
  rfl

theorem read_lift (h : Seen xs ([] ++ initial polys) i ms)
    (hdr : InitialLift ms p values replies) :
    p.Opened xs values ∧
    (2 ≤ i → p.Sent xs Tag.first.label replies.first ∧ p.Sent xs Tag.second.label replies.second) ∧
    Counts (([] ++ initial polys) ++ ms) 0 0 := by
  obtain ⟨data,a,b,c,u,v,z,rfl,ea,eb,ec⟩ := hdr
  refine ⟨⟨a,⟨(data,a),?_,rfl⟩,u,ea⟩,?_,?_⟩
  · have eq := h.left.head
    rw [sparse_count _ _ (by decide)] at eq
    exact eq
  · intro le
    refine ⟨⟨b,?_,v,eb⟩,⟨c,?_,z,ec⟩⟩
    · have eq := h.left.point (tag := .first) 1 0 (by omega) rfl rfl
      rw [sparse_count _ _ (by decide)] at eq
      exact eq
    have eq := h.left.point (tag := .second) 2 0 le rfl rfl
    rw [sparse_count _ _ (by decide)] at eq
    exact eq
  constructor <;>
    rw [count_join,sparse_count _ _ (by decide),liftHead,count_join,count_empty] <;> rfl

theorem read_key {size : p.count = r} (h : Seen xs ([] ++ initial polys) i ms)
    (hdr : InitialKey ms p size values) :
    p.plain xs size = some values ∧ Counts (([] ++ initial polys) ++ ms) 0 0 := by
  obtain ⟨data,a,rfl,eq⟩ := hdr
  refine ⟨(p.simple xs size _).mpr ⟨(data,a),?_,eq⟩,?_⟩
  · have eq := h.head
    rw [sparse_count _ _ (by decide)] at eq
    exact eq
  constructor <;> rw [count_join,sparse_count _ _ (by decide)] <;> rfl
def LiftBody (ms : Script) (p : Plan r) (values : Fin r → K) (replies : Replies r)
    (y : K) (u : Main) :=
  ∃ head tail, ms = head ++ tail ∧ InitialLift head p values replies ∧ Lifted tail y u

def KeyBody (ms : Script) (p : Plan r) (size : p.count = r) (values : Fin r → K)
    (y : K) (u : Key) :=
  ∃ head tail, ms = head ++ tail ∧ InitialKey head p size values ∧ Plain tail y u

theorem LiftBody.length {u : Main} {y : K} (h : LiftBody ms p values replies y u) :
    ms.length = 2+(r+2)+22 := by
  obtain ⟨a,b,rfl,hdr,_,_,_,_,rfl,_⟩ := h
  simp only [List.length_append,hdr.length,lifted,Round.length,final,List.length_cons,List.length_nil]

theorem KeyBody.length {u : Key} {y : K} {size : p.count = r}
    (h : KeyBody ms p size values y u) : ms.length = 13 := by
  obtain ⟨a,b,rfl,hdr,_,_,_,rfl,_⟩ := h
  simp only [List.length_append,hdr.length,plain,Round.length,final,List.length_cons,List.length_nil]

theorem read_main {q : HayateReadOpening.Entry r} {v : HayateAuthenticated.Main prof r}
    {ps : Fin 18 → Pair} (sent : Seen xs [] i (initial ps ++ ms))
    (entry : q = ⟨v.size,v.batch.req⟩) (schedule : v.batch.sent = HayateReadBatch.coeff ∘ ps)
    (h : LiftBody ms p v.batch.opened v.replies v.y v.tail) :
    HayateReadOpening.rotation xs p q i = some (HayateAnnouncements.main v i) := by
  apply (HayateReadOpening.main _ _ _ _ _).mpr
  refine ⟨⟨entry,schedule.symm ▸ sparse sent.left⟩,?_⟩
  intro le
  obtain ⟨a,b,rfl,hdr,rest⟩ := h
  have next := sent.right (by rw [initial_size];exact le)
  rw [initial_size] at next
  obtain ⟨op,d,totals⟩ := read_lift next.left hdr
  refine ⟨op,d,?_⟩
  intro hi
  have later := next.right (by rw [hdr.length];exact hi)
  rw [hdr.length,← Nat.sub_sub] at later
  exact later.lifted totals rest

theorem read_switch {q : HayateReadOpening.Entry (26*g+13)}
    {v : HayateAuthenticated.Key prof g}
    {p : Plan (26*g+13)} {size : p.count = 26*g+13}
    {ps : Fin 11 → Pair} (sent : Seen xs [] i (initial ps ++ ms))
    (entry : q = ⟨v.size,v.batch.req⟩) (schedule : v.batch.sent = HayateReadBatch.coeff ∘ ps)
    (h : KeyBody ms p size v.batch.opened v.y v.tail) :
    HayateReadOpening.switching xs p size q i = some (HayateAnnouncements.key v i) := by
  apply (HayateReadOpening.key _ _ _ _ _ _).mpr
  refine ⟨⟨entry,schedule.symm ▸ sparse sent.left⟩,?_⟩
  intro le
  obtain ⟨a,b,rfl,hdr,rest⟩ := h
  have next := sent.right (by rw [initial_size];exact le)
  rw [initial_size] at next
  obtain ⟨op,totals⟩ := read_key next.left hdr
  refine ⟨op,?_⟩
  intro hi
  have later := next.right (by rw [hdr.length];exact hi)
  rw [hdr.length] at later
  exact later.plain totals rest
end
end FormalProof4FHE.HasteBoots.HayateRustVisibility
