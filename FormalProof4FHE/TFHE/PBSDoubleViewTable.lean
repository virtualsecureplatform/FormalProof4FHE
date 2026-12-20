module
public import FormalProof4FHE.TFHE.PBSDoubleViewPlan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Cone (Slice rename includeGate demand slice)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "J" => slice n os [Prod.fst o,Prod.snd o]
local notation "C" => Slice.code (slice n (o::os) [0])

local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits t d ps)
variable {p q e b m r : ℕ}

variable {a i g u : ℕ}
local notation "D" => Cone.distinct n os

theorem through42 (h : (D).length ≤ 1699) :
    (P).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      (D).length * (1/2^189) :=
  Rooted.per bits t 42 rows os (e := 193) (i := 0) Hybrid.budget42 plan h
    (by decide) (by decide) (by decide +kernel)

theorem through44 (h : (D).length ≤ 1723) :
    (P).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤
      (D).length * (1/2^183) :=
  Rooted.per bits t 44 rows os (e := 187) (i := 0) Hybrid.budget44 plan h
    (by decide) (by decide) (by decide +kernel)

theorem through46 (h : (D).length ≤ 1799) :
    (P).real (Set.ofPred (Tilt.failure bits t 46 os)) ≤
      (D).length * (1/2^164) :=
  Rooted.per bits t 46 rows os (e := 168) (i := 0) Hybrid.budget46 plan h
    (by decide) (by decide) (by decide +kernel)

theorem through48 (h : (D).length ≤ 1867) :
    (P).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      (D).length * (1/2^147) :=
  Rooted.per bits t 48 rows os (e := 151) (i := 0) Hybrid.budget48 plan h
    (by decide) (by decide) (by decide +kernel)

theorem eachStrong48 (h : Rooted.fits n 1835 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^147) :=
  Rooted.each bits t 48 rows os (e := 159) Hybrid.budget48 plan h
    (by decide) (by decide +kernel)

theorem through55 (h : (D).length ≤ 2051) :
    (P).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      (D).length * (1/2^101) :=
  Rooted.per bits t 55 rows os (e := 105) (i := 0) Hybrid.budget55 plan h
    (by decide) (by decide) (by decide +kernel)

theorem joint55 (h : (D).length ≤ 2254) :
    (P).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      (1/2^40) :=
  Rooted.joint bits t 55 rows os (e := 54) (i := 1) Hybrid.budget55 plan h
    (by decide) (by decide) (by decide +kernel)

theorem once55 (h : (D).length ≤ 2186) :
    (P).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      (1/2^57) :=
  Rooted.joint bits t 55 rows os (e := 71) (i := 1) Hybrid.budget55 plan h
    (by decide) (by decide) (by decide +kernel)

theorem per69 (h : (D).length ≤ 2298) :
    (P).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      (D).length * (1/2^40) :=
  Rooted.per bits t 69 rows os (e := 43) (i := 1) Hybrid.budget69 plan h
    (by decide) (by decide) (by decide +kernel)

theorem through69 (h : (D).length ≤ 2263) :
    (P).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      (D).length * (1/2^48) :=
  Rooted.per bits t 69 rows os (e := 52) (i := 0) Hybrid.budget69 plan h
    (by decide) (by decide) (by decide +kernel)

theorem each69 (h : Rooted.fits n 2263 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      os.length * (1/2^40) :=
  Rooted.each bits t 69 rows os (e := 52) Hybrid.budget69 plan h
    (by decide) (by decide +kernel)

theorem eachStrong69 (h : Rooted.fits n 2227 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      os.length * (1/2^48) :=
  Rooted.each bits t 69 rows os (e := 61) Hybrid.budget69 plan h
    (by decide) (by decide +kernel)

theorem per72 (h : (D).length ≤ 2297) :
    (P).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (D).length * (1/2^40) :=
  Rooted.per bits t 72 rows os (e := 43) (i := 2) Hybrid.budget72 plan h
    (by decide) (by decide) (by decide +kernel)

theorem through72 (h : (D).length ≤ 2291) :
    (P).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (D).length * (1/2^41) :=
  Rooted.per bits t 72 rows os (e := 45) (i := 0) Hybrid.budget72 plan h
    (by decide) (by decide) (by decide +kernel)

theorem each72 (h : Rooted.fits n 2263 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^40) :=
  Rooted.each bits t 72 rows os (e := 52) Hybrid.budget72 plan h
    (by decide) (by decide +kernel)

theorem eachStrong72 (h : Rooted.fits n 2255 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^41) :=
  Rooted.each bits t 72 rows os (e := 54) Hybrid.budget72 plan h
    (by decide) (by decide +kernel)
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
