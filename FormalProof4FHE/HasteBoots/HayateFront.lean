module
public import FormalProof4FHE.HasteBoots.HayateWhirScript
public import FormalProof4FHE.HasteBoots.HayatePcs

@[expose] public section
/-!
# The initial zero-fold round

The first received word is constructed after drawing the row
coefficients. The remaining words, messages, replies and terminal
table are part of the submitted proof. There is no initial sumcheck
message when the block size is one.
-/
namespace FormalProof4FHE.HasteBoots.HayateFront

open HayateGoldSix (K)
open HayateChecks HayateBundles HayateCandidates HayateWhir HayateScript HayateWhirScript
open HayateSumcheck (Claim)
open HayateFold (Params)
open WhirFoldTransfer (layout)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open LiftWhirAndGkr (round7AgreementUpper)
open HayateEta (beta)
open scoped Classical
noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

structure Head (d : ℕ) (agr : ℚ) (bs : List Bool) where
  t : ℕ
  nonneg : 0 ≤ agr
  power : agr^t ≤ (1:ℚ) / ((2^268 : ℕ) : ℚ)
  fits : t ≤ 576
  small : d ≤ 18
  y : K
  rest : Proof d bs

variable {b d : ℕ} {agr : ℚ} {bs : List Bool}

def expand (v : Fin (2^b) → K) : Word b 0 :=
  fun i j => v (layout b 0 (i,j))

theorem flatten (v : Fin (2^b) → K) : flat (expand v) = v := by
  funext i
  simp [flat,expand]

namespace Head
variable (h : Head d agr bs) (p : Params b 0 d agr) (v : Fin (2^b) → K)

def proof : Proof d (bill 0 bs) :=
  .next (b := b) (k := 0) (d := d) (t := h.t)
    ⟨agr,p,h.nonneg,h.power,h.fits,expand v,Fin.elim0,h.small⟩ h.y h.rest

theorem book : (h.proof p v).book = (Code.fromParams p).book v := by
  change source p (expand v) = _
  rw [← Code.source_eq,flatten]

def program (c : Claim) := (h.proof p v).program c

theorem recorded {log : Log} {c : Claim} {ok : Prop}
    (run : Runs log (h.program p v c) ok) (accept : ok) :
    Chain log c ((Code.fromParams p).book v) := by
  rw [← h.book p v]
  exact (h.proof p v).recorded _ run accept

end Head

def mainTail := bill 4 (bill 4 (finalBill 4))
def keyTail := bill 3 (finalBill 2)

def count (prof : Protocol16BlowupProfile) : ℕ :=
  WhirClassicalRounds.draws (HayateRounds.schedule prof true true) 0

theorem valid (prof : Protocol16BlowupProfile) :
    let a := round7AgreementUpper (beta prof)
    0 ≤ a ∧ a^(count prof) ≤ (1:ℚ) / ((2^268 : ℕ) : ℚ) ∧ count prof ≤ 576 ∧
    count prof = WhirClassicalRounds.draws (HayateRounds.schedule prof true false) 0 := by
  cases prof <;> decide +kernel

def main (prof : Protocol16BlowupProfile) (y : K) (rest : Proof 18 mainTail) :
    Head 18 (round7AgreementUpper (beta prof)) mainTail :=
  ⟨count prof,(valid prof).1,(valid prof).2.1,(valid prof).2.2.1,le_rfl,y,rest⟩

def key (prof : Protocol16BlowupProfile) (y : K) (rest : Proof 11 keyTail) :
    Head 11 (round7AgreementUpper (beta prof)) keyTail :=
  ⟨count prof,(valid prof).1,(valid prof).2.1,(valid prof).2.2.1,by decide,y,rest⟩

end
end FormalProof4FHE.HasteBoots.HayateFront
