module
public import FormalProof4FHE.HasteBoots.HayateClaimPlans

@[expose] public section
/-!
# Adapting the fixed claim lemma to a claim recovered from the page

The decoder sees only the page and earlier tapes. It can obtain its
own claim at each invocation. The external equality check compares
that claim with the packet output. The proof below uses the fixed
claim reader only at the observed prefixes.
-/
namespace FormalProof4FHE.HasteBoots.HayateClaimBinding

open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update result)
open HayatePublication (Index)
open HayateHistory (Page)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents sent Decoder)
open HayateAffine (Public)
open HayateReadPhases (Parts)
open HayateNativeReader (Context reader)
open HayateExecution (bill)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {P X Y : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}

open HayatePackedReader (fixed)
open HayateClaimPlans (Derives)
open WhirMultiProof (Cache)

structure Binding (s : Contents fmt) (f : Fields u a b) where
  parse : Decoder s f
  pub : Claim k → Public r
  present : Cache → Claim k → Page → List Tape → Prop
  proves : ∀ (c : Claim k) (x : s.Source) p (l : List Tape) (old : Cache), l.length = (bill v).length →
    (∀ i : Index v, ∃ z, present old c z (l.take i.val) ∧
      parse i z (l.take i.val) = some (sent s f x p (l.take i.val))) →
    cert.check (pub c) p (result (v p) l True).x c

/-- A check against the actual log may strengthen the comparison.
It leaves the decoder's inputs unchanged. -/
def Binding.restrict (rule : Binding s f) (check : Cache → Claim k → Page → List Tape → Prop) :
    Binding s f where
  parse := rule.parse
  pub := rule.pub
  present db c z l := rule.present db c z l ∧ check db c z l
  proves := by
    intro c x p l db len ok
    refine rule.proves c x p l db len ?_
    intro i
    obtain ⟨z,h,e⟩ := ok i
    exact ⟨z,h.1,e⟩

variable {H A : Type}

def Local (process : Context H → Context A) :=
  ∀ z l p q, p z l = q z l → process p z l = process q z l

theorem compose {B : Type} {p : Context H → Context A} {q : Context A → Context B}
    (hp : Local p) (hq : Local q) : Local (q ∘ p) :=
  fun z l a b e => hq z l _ _ (hp z l a b e)

def headers (provide : Context (H × Claim k)) : Context H :=
  fun z l => (provide z l).map Prod.fst

theorem same (provide : Context (H × Claim k)) (z : Page) (l : List Tape)
    (c : Claim k) (ok : ∃ t, provide z l = some (t,c)) :
    fixed c (headers provide) z l = provide z l := by
  obtain ⟨t,eq⟩ := ok
  simp only [fixed,headers,eq,Option.map_some]

theorem point (slot : ℕ) (run : Page → A → Parts s f) (i : Index v) (z : Page)
    (l : List Tape) {p q : Context A} (h : p z l = q z l) :
    reader slot run p i z l = reader slot run q i z l := by
  simp only [reader,HayateReadPhases.decoder,h]

def bind (slot : ℕ) (run : Page → A → Parts s f) (pub : Claim k → Public r)
    (process : Context (H × Claim k) → Context A) (depends : Local process)
    (derive : ∀ c head, Derives slot run (process (fixed c head)) c (pub c))
    (provide : Context (H × Claim k)) : Binding s f where
  parse := reader slot run (process provide)
  pub := pub
  present _ c z l := ∃ t, provide z l = some (t,c)
  proves := by
    intro c x p l _ len ok
    apply derive c (headers provide) p l
    apply HayateReadSlots.scan _ _ _ _ _ x _ _ len
    intro i
    obtain ⟨z,hc,e⟩ := ok i
    exact ⟨z,(point slot run i _ _ (depends _ _ _ _ (same provide _ _ _ hc))).trans e⟩

end
end FormalProof4FHE.HasteBoots.HayateClaimBinding
