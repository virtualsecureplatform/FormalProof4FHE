module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuthBudget

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuthTraffic
open WhirHonestSiblings (Shape)
open WhirHonestAdaptivePlan (value cost)
open WhirNativeFractionAuthLimit (Bounded path limit)
open WhirNativeFractionAuthBase (chain row mask reduce)
open WhirNativeFractionPath (visits visitBound sizes)
open WhirNativeFractionRootMeter (meter)
open WhirNativeFractionInstanceGroups (groups)
open WhirGroupSlots (Row Table Accepted)
open WhirProofRounds (Opening authenticate)
open WhirCacheAgreement (Commitments)
open WhirProofProgram (Base base)
open WhirForkExecution (Check)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
noncomputable section

variable (w : World) (f : ℕ → ℕ)

open WhirNativeFractionAuthBudget (baseWeight extWeight basePrice)
open WhirProofLoop (Proof)

def cap (n parents len : ℕ) := n*f len + parents*f 134

def maxCost := 4*cap f 106 975 120 + cap f 106 975 212 + cap f 78 595 408 +
    cap f 47 345 408 + cap f 34 301 168

structure Schedule (d n : ℕ) (xs : List ℕ) : Prop where
  shape : Shape d xs
  len : xs.length ≤ n

theorem capAt {d n : ℕ} {xs : List ℕ} (req : Schedule d n xs) (len : ℕ) :
    limit f len xs d ≤ cap f n (WhirNativeFractionPath.bound d n) len :=
  Nat.add_le_add (Nat.mul_le_mul_right _ req.len)
    (Nat.mul_le_mul_right _ (visitBound req.shape n req.len))

variable (c : Commitments) (mr : Digest) (t : Table) (p : Proof)
    (a b u v : List ℕ)

def total :=
  meter w f (base (groups c) c mr t a p.firstPath) +
  meter w f (authenticate c.ctx p.initial.msg.nextRoot 1 13 b p.secondPath) +
  meter w f (authenticate c.ctx p.second.msg.nextRoot 2 12 u p.thirdPath) +
  meter w f (authenticate c.ctx p.third.msg.nextRoot 3 13 v p.final.opening)

variable (prepared : Accepted (groups c) t)
    (ha : Schedule 15 106 a) (hb : Schedule 13 78 b)
    (hu : Schedule 12 47 u) (hv : Schedule 13 34 v)

include prepared ha hb hu hv in
theorem bounded : total w f c mr t p a b u v ≤ maxCost f := by
  have baseCap : basePrice f a ≤ 4*cap f 106 975 120 + cap f 106 975 212 := by
    have s := capAt f ha 120
    have m := capAt f ha 212
    rw [sizes.1.1] at s m
    exact Nat.add_le_add (Nat.mul_le_mul_left _ s) m
  have bCap := capAt f hb 408
  have uCap := capAt f hu 408
  have vCap := capAt f hv 168
  rw [sizes.2.1.1] at bCap
  rw [sizes.2.2.1.1] at uCap
  rw [sizes.2.2.2.1] at vCap
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    ((baseWeight w f c mr t a p.firstPath prepared ha.shape).upper.trans baseCap)
    ((extWeight w f c.ctx p.initial.msg.nextRoot 1 b p.secondPath hb.shape).upper.trans bCap))
    ((extWeight w f c.ctx p.second.msg.nextRoot 2 u p.thirdPath hu.shape).upper.trans uCap))
    ((extWeight w f c.ctx p.third.msg.nextRoot 3 v p.final.opening hv.shape).upper.trans vCap)

def sponge (n : ℕ) := 1 + (42+n)/136

include prepared ha hb hu hv in
theorem traffic :
    total w (fun _ => 1) c mr t p a b u v ≤ 6805 ∧
    total w id c mr t p a b u v ≤ 949608 ∧
    total w (fun _ => 64) c mr t p a b u v ≤ 435520 ∧
    total w sponge c mr t p a b u v ≤ 13860 := by
  have step := fun f => bounded w f c mr t p a b u v prepared ha hb hu hv
  exact ⟨step _,step _,step _,step _⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuthTraffic
