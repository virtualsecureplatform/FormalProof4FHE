# References

- S. Goldwasser, Y. Kalai, C. Peikert, and V. Vaikuntanathan,
  *Robustness of the Learning with Errors Assumption*, ICS 2010.
- B. Applebaum, D. Cash, C. Peikert, and A. Sahai,
  *Fast Cryptographic Primitives and Circular-Secure Encryption Based on Hard Learning Problems*,
  CRYPTO 2009.
- Z. Brakerski and V. Vaikuntanathan,
  *Fully Homomorphic Encryption from Ring-LWE and Security for Key Dependent Messages*,
  CRYPTO 2011.
- Z. Brakerski, S. Goldwasser, and Y. Tauman Kalai,
  *Black-Box Circular-Secure Encryption Beyond Affine Functions*,
  IACR ePrint 2009/485 (full version), TCC 2011.
- D. Micciancio and V. Vaikuntanathan,
  *SoK: Learning with Errors, Circular Security, and Fully Homomorphic Encryption*,
  PKC 2024, DOI: 10.1007/978-3-031-57728-4_10.
- R. W. F. Lai, M. Swarnakar, and I. K. Y. Woo,
  *Leaky LWE: Learning with Errors with Semi-Adaptive Secret- and Error-Leakage*,
  IACR Communications in Cryptology 2(3), 2025, DOI: 10.62056/ah89ksuc2.
  The error-only application uses Definition 3, Condition 2, Theorem 3, and Remark 2; the local
  file is `../refs/leakeylwe.pdf` relative to the repository root.
- A. Jain, H. Lin, Z. Liu, and S. Saha,
  *New Techniques for Fast and Shallow FHE Bootstrapping and Beyond*,
  IACR ePrint 2026/1730. The algebraic core of the Binary-NTT RLWE, quadratic-hint RLWE,
  small-secret quadratic-hint RLWE, and search-to-decision reductions is checked in
  `FormalProof4FHE.RLWE.BinaryNTTSecurity`; the local reference is `../refs/2026-1730.pdf`.
- C. Gentry, A. Sahai, and B. Waters,
  *Homomorphic Encryption from Learning with Errors: Conceptually-Simpler,
  Asymptotically-Faster, Attribute-Based*, CRYPTO 2013.
- R. Gay and R. Pass,
  *Indistinguishability Obfuscation from Circular Security*,
  IACR ePrint 2020/1010.
- J. Nguyen,
  *GG-GSW: Chosen-Ciphertext Secure Leveled FHE From Gadget Trapdoors*,
  IACR ePrint 2026/316. The current manuscript marks the proof of Theorem 4.1 as incorrect and
  its IND-CCA1 claims as unsupported.
- I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène,
  *Faster Fully Homomorphic Encryption: Bootstrapping in Less Than 0.1 Seconds*,
  ASIACRYPT 2016.
- C. Lee, S. Min, J. Seo, and Y. Song,
  *Faster TFHE Bootstrapping with Block Binary Keys*, IACR ePrint 2023/958.
- L. Bergerat, I. Chillotti, D. Ligier, J.-B. Orfila, A. Roux-Langlois, and S. Tap,
  *New Secret Keys for Enhanced Performance in (T)FHE*, IACR ePrint 2023/979.
- K. Pietrzak, *Subspace LWE*, TCC 2012.
- V. Lyubashevsky, C. Peikert, and O. Regev,
  *On Ideal Lattices and Learning with Errors Over Rings*, Journal of the ACM 60(6), 2013.
- C. Peikert, O. Regev, and N. Stephens-Davidowitz,
  *Pseudorandomness of Ring-LWE for Any Ring and Modulus*, STOC 2017.
- K. Boudgoust, C. Jeudy, A. Roux-Langlois, and W. Wen,
  *On the Hardness of Module-LWE with Binary Secret*, PKC 2021.
- K. Boudgoust, C. Jeudy, A. Roux-Langlois, and W. Wen,
  *On the Hardness of Module Learning With Errors with Short Distributions*, 2022.
- Z. Brakerski and N. Döttling,
  *Lossiness and Entropic Hardness for Ring-LWE*, 2020.
- M. Bolboceanu, Z. Brakerski, R. Perlman, and D. Sharma,
  *Order-LWE and the Hardness of Ring-LWE with Entropic Secrets*, ASIACRYPT 2019.
- C. Peikert and Z. Pepin,
  *Algebraically Structured LWE, Revisited*, 2024.
- O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
  Journal of the ACM 56(6), 2009.
- D. Tuma, Q. Dao, J. Waters, A. Hicks, and N. Hopper,
  *VCVio: Verified Cryptography in Lean via Oracle Effects and Handlers*, 2026.
- Anthropic PBC,
  *Rounding costs one unknown* (`notes/000062-lwr-from-lwe`),
  in `anthropics/crypto-notes` (<https://github.com/anthropics/crypto-notes>, commit `a9d52cd52`),
  dual-licensed under MIT / CC0 1.0, Copyright Anthropic PBC.
  The LWR-to-LWE reduction theorems (Theorem 3.4, Proposition 4.1, Theorem 5.1, Theorem 5.2,
  Proposition 6.1, Theorem 6.2, and `FromGaussian`) were ported and re-formalized natively in
  `FormalProof4FHE.LWE.Estimator.LWR` and `FormalProof4FHE.LWE.Estimator.LWRTheory` without any
  external submodule dependency, together with `FormalProof4FHE` extensions for structured
  Ring/Module-LWR over negacyclic quotient rings, exact/CRT ring non-unit densities, and
  Prest Rényi tailcut security transfers.
