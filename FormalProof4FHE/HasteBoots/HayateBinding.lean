module
public import FormalProof4FHE.HasteBoots.HayateCommitted

@[expose] public section
/-!
# QROM reduction for registered packets with Merkle multiproofs

This result leaves one explicit hash event for completed transcripts.
There is no assumption that a quantum query log can be read out as a
classical cache. Choosing useful snapshots and proving the event rare
for any particular oracle implementation require separate arguments.
-/
namespace FormalProof4FHE.HasteBoots.HayateBinding

open HayateProfiles (Tape)
open HayateCommitted (Packet checked refines)
open HayateStage (mainBill keyBill)
open HayateAddress (Leaf)
open HayateDecoding (Submission)
open HayateRolePrefix (Seen)
open HayateRole (Role)
open HayateExecution (bill stoppedEarly)
open HayatePartial (matchedAt)
open HayateCircuit (Reading Claim)
open HayateCertified (Certificate)
open HayateDispatch (Plan)
open HayateNative (Batch fusedRole prefixRole keyRole)
open HayateSecurity (Check Sound Event Public fails gap)
open HayateFiatShamir (success)
open HayateReplay (success_mono)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

abbrev Selected (D : Type) (W : QReg → Type) (A : Type) := (D → Tape) → Leaf W → A

structure Both (D : Type) (W : QReg → Type) (d r : ℕ) (bs : List Bool)
    (d' r' : ℕ) (bs' : List Bool) where
  final : Selected D W Cache
  first : Selected D W (Packet d r bs)
  second : Selected D W (Packet d' r' bs')

structure Sources (D : Type) (W : QReg → Type) (prof : Protocol16BlowupProfile) (r k : ℕ) where
  final : Selected D W Cache
  main : Selected D W (HayateAuthenticated.Main prof r)
  key : Selected D W (HayateAuthenticated.Key prof k)

variable {D P X Y P' X' Y' : Type} {W : QReg → Type}
    {k r d g j n r' d' g' j' n' h : ℕ}
    {bs xs ys bs' xs' ys' : List Bool}
    {v : P → Role r d g j n bs X Y xs ys}
    {w : P' → Role r' d' g' j' n' bs' X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {m : Seen v} {s : Seen w}

def Sources.packets {prof : Protocol16BlowupProfile} (a : Sources D W prof r k)
    (small : k ≤ 1024) : Both D W 18 r (mainBill r) 11 (26*k+13) keyBill :=
  ⟨a.final,fun f l => HayateCommitted.main (a.main f l),
    fun f l => HayateCommitted.key small (a.key f l)⟩

variable (e : Both D W d r bs d' r' bs')
    (p : Plan D W (bill v) (bill w)) (a : Submission D W m) (b : Submission D W s)
    (left : Certificate main) (right : Certificate key)

def Both.loss : Event D W := fun f l =>
  (e.first f l).loss (e.final f l) ∨ (e.second f l).loss (e.final f l)

def accepted : Check D W k := fun f l c =>
  stoppedEarly p f l ∨ ((∀ i, matchedAt p i f l) ∧
    checked (e.first f l) (e.final f l) a left p.encode p.first f l c ∧
    checked (e.second f l) (e.final f l) b right p.encode p.second f l c)

/-- Interrupted paths incur only the cost in the replay estimate. -/
def exposure (c : Public D W k) : Event D W := fun f l =>
  accepted e p a b left right f l (c f l) ∧ ¬ stoppedEarly p f l ∧ e.loss f l

def protectedRun : Check D W k := fun f l c =>
  accepted e p a b left right f l c ∧ (stoppedEarly p f l ∨ ¬ e.loss f l)

theorem refinesBoth (f : D → Tape) (l : Leaf W) (c : Claim k)
    (ok : protectedRun e p a b left right f l c) : HayateBound.accepted p a b left right f l c := by
  rcases ok with ⟨stop|⟨hdr,first,last⟩,good⟩
  · exact Or.inl stop
  rcases good with halt|safe
  · exact Or.inl halt
  obtain ⟨one,two⟩ := not_or.mp safe
  exact Or.inr ⟨hdr,refines _ _ _ _ _ _ _ _ _ first one,refines _ _ _ _ _ _ _ _ _ last two⟩

variable [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)

def Guarantee :=
  Sound I adv ρ (protectedRun e p a b left right) ∧
  ∀ c : Public D W k,
    let event := fun f l => accepted e p a b left right f l (c f l) ∧ fails (c f l)
    let lost := success I adv ρ (exposure e p a b left right c)
    success I adv ρ event ≤ lost + ENNReal.ofReal (1/(2:ℝ)^132) ∧
    (lost ≤ ENNReal.ofReal (15/(2:ℝ)^132) → success I adv ρ event ≤ ENNReal.ofReal (1/(2:ℝ)^128))

theorem guarantee (base : Sound I adv ρ (HayateBound.accepted p a b left right)) :
    Guarantee e p a b left right I adv ρ := by
  have sound : Sound I adv ρ (protectedRun e p a b left right) := by
    intro c
    refine (success_mono I adv ρ _ _ ?_).trans (base c)
    exact fun f l z => ⟨refinesBoth _ _ _ _ _ _ _ _ _ z.1,z.2⟩
  refine ⟨sound,?_⟩
  intro c
  let event : Event D W := fun f l => accepted e p a b left right f l (c f l)
  have h : success I adv ρ
      (gap event (protectedRun e p a b left right) c) ≤
      success I adv ρ (exposure e p a b left right c) := by
    apply success_mono
    rintro f l ⟨yes,no⟩
    have loss : e.loss f l := by_contra fun ok => no ⟨yes,Or.inr ok⟩
    exact ⟨yes,fun halt => no ⟨yes,Or.inl halt⟩,loss⟩
  exact ⟨(HayateSecurity.transfer I adv ρ sound event c).trans (add_le_add h le_rfl),
    fun small => HayateSecurity.pq128 I adv ρ sound event c (h.trans small)⟩

variable {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (prof : Protocol16BlowupProfile)
include hq hQ qt qt'

theorem protocol16 (u : Batch)
    (p : Plan D W (bill (fusedRole (g := g) u)) (bill (keyRole (g := h) u)))
    (unique : Function.Injective p.encode)
    (rot : Submission D W (HayateVisible.main16 (g := g) prof u))
    (sw : Submission D W (HayateVisible.switching (g := h) prof u))
    (src : Sources D W prof u.rows16 u.gates) :
    Guarantee (src.packets u.size) p rot sw (HayatePublic.fused u) (HayatePublic.switching u) I adv ρ :=
  guarantee _ _ _ _ _ _ I adv ρ
    (HayateBound.protocol16 I adv ρ hq hQ qt qt' prof u p unique rot sw)

theorem protocol17 (u : Batch)
    (p : Plan D W (bill (prefixRole (g := g) u)) (bill (keyRole (g := h) u)))
    (unique : Function.Injective p.encode)
    (rot : Submission D W (HayateVisible.main17 (g := g) prof u))
    (sw : Submission D W (HayateVisible.switching (g := h) prof u))
    (src : Sources D W prof u.rows17 u.gates) :
    Guarantee (src.packets u.size) p rot sw (HayatePublic.prefixed u) (HayatePublic.switching u) I adv ρ :=
  guarantee _ _ _ _ _ _ I adv ρ
    (HayateBound.protocol17 I adv ρ hq hQ qt qt' prof u p unique rot sw)

theorem one16
    (p : Plan D W (bill (HayateSingle.fused (g := g))) (bill (HayateSingle.switching (g := h))))
    (unique : Function.Injective p.encode)
    (rot : Submission D W (HayateVisible.single16 (g := g) prof))
    (sw : Submission D W (HayateVisible.singleKey (g := h) prof))
    (src : Sources D W prof 162 1) :
    Guarantee (src.packets (by decide)) p rot sw HayatePublic.single16 HayatePublic.singleKey I adv ρ :=
  guarantee _ _ _ _ _ _ I adv ρ
    (HayateBound.one16 I adv ρ hq hQ qt qt' prof p unique rot sw)

theorem one17
    (p : Plan D W (bill (HayateSingle.prefixed (g := g))) (bill (HayateSingle.switching (g := h))))
    (unique : Function.Injective p.encode)
    (rot : Submission D W (HayateVisible.single17 (g := g) prof))
    (sw : Submission D W (HayateVisible.singleKey (g := h) prof))
    (src : Sources D W prof 156 1) :
    Guarantee (src.packets (by decide)) p rot sw HayatePublic.single17 HayatePublic.singleKey I adv ρ :=
  guarantee _ _ _ _ _ _ I adv ρ
    (HayateBound.one17 I adv ρ hq hQ qt qt' prof p unique rot sw)

end
end FormalProof4FHE.HasteBoots.HayateBinding
