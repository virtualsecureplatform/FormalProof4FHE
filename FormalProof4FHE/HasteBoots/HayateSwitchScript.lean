module
public import FormalProof4FHE.HasteBoots.HayateSwitchPacket
public import FormalProof4FHE.HasteBoots.HayateSwitchExtract

@[expose] public section
/-! The projected verifier as a public-coin dialogue. Every prover move
occurs at its actual challenge boundary. Strategies can depend arbitrarily
on earlier challenges. The first row vector is requested in one block. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

open Plan
set_option maxRecDepth 11000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

variable {Y E : Type} [Fintype Y] [Field E] [Fintype E] {p q : Plan E}


structure Channel (Y : Type) [Fintype Y] {E : Type} [Field E] [Fintype E] (p : Plan E) where
  points : Sampler Y p.Points
  ids : Sampler Y p.Draws
  coeff : ∀ ids : p.Draws, Sampler Y (p.Coeff ids)

def Channels (Y : Type) [Fintype Y] : {p : Plan E} → Route p → Type
  | p,.last _ => Channel Y p
  | p,.step _ tail => Channel Y p × Channels Y tail

def first : {p : Plan E} → {s : Route p} → Channels Y s → Channel Y p
  | _,.last _,c => c
  | _,.step _ _,c => c.1

def initial : (d : ℕ) → Sampler Y (Fin d → E) → d ≤ 3 →
    ((Fin d → E) → Script Y) → Script Y
  | 0,_,_,k => k Fin.elim0
  | d+1,s,h,k => .draw (s.rows (Nat.succ_pos d) h) k

def rounds (coin : Sampler Y E) : (d : ℕ) → E →
    ((Fin d → E) → E → Script Y) → Script Y
  | 0,v,k => k Fin.elim0 v
  | d+1,v,k => .send fun poly : Poly2 E =>
      .draw coin.one fun x =>
        rounds coin d (advance v poly x) fun γ => k (Fin.cons x γ)

def script (coin : Sampler Y E) :
    {p : Plan E} → (s : Route p) → Channels Y s → p.State → Script Y
  | p,.last _,c,u => .send fun a : p.Message =>
      .draw c.ids.one fun ids => .finish (u.check a ids)
  | _,@Route.step _ _ _ q l tail,c,u =>
      .send fun y : q.Columns =>
      .draw (first (s := tail) c.2).points.one fun z =>
      .send fun r : q.Replies =>
      .draw c.1.ids.one fun ids =>
      .draw (c.1.coeff ids).one fun β =>
        rounds coin q.d (u.reduced ids β).v fun γ v =>
          script coin tail c.2 (nextState l u y z r ids β γ v)

structure Source (Y : Type) [Fintype Y] {E : Type} [Field E] [Fintype E]
    {p : Plan E} (s : Route p) where
  coin : Sampler Y E
  head : Sampler Y (Fin p.d → E)
  short : p.d ≤ 3
  steps : Channels Y s

variable {s : Route p}

def Source.opening (src : Source Y s) (y : p.Columns) (w : p.Message) (v : Bits p.d → E)
    (fail : p.Points → p.Replies → Prop) : Script Y :=
  .draw (first (s := s) src.steps).points.one fun z =>
  .send fun r : p.Replies =>
  if fail z r then
    initial p.d src.head src.short fun γ =>
      script src.coin s src.steps (p.afterFold z y r w γ (combine γ v))
  else .finish False

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
