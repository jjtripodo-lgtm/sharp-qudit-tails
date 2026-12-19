# Sharp communication tails for exact qudit simulation

John Tripodo · 18 December 2026

How large must the message alphabet be when two parties simulate a quantum system exactly? The shared random seed specifies an alphabet of size L before either input is known. For each fixed dimension d ≥ 4 the sharp tail exponent is 1/(d−2).

* **PaperOne.achievability** gives one jointly measurable protocol for every density matrix and every finite POVM. For all real x ≥ 1 the probability that L exceeds x is at most C(d) x^(−1/(d−2)).
* **PaperOne.obstruction** shows that even for pure states and binary rank-one tests, every such exact protocol has infinite moment of order 1/(d−2). No larger power-law exponent works.

For example, in dimension four a tail of order 1/√x is possible, while the mean of √L must diverge. The cost counts available messages at each seed. Unbounded shared randomness and local computation are allowed.

## Prior work

Maciej Nowicki and Eve (ChatGPT) stated the same sharp exponent and critical-moment divergence in [*Haeōri ∿ Ŋuel* (Zenodo, 17 December 2026)](https://doi.org/10.5281/zenodo.25339308), before the first version of the manuscript. Version 1 omitted this citation. This repository gives separate Lean proofs and claims no priority for the theorem.

## Read the proofs

[Challenge.lean](Challenge.lean) isolates the definitions and statements. Its two placeholders specify the comparison targets. [Solution.lean](Solution.lean) contains the complete proofs with no placeholders. The two main theorems appear at the end of the file in namespace PaperOne.

The construction uses measurable Gram factorization, dyadic subdivision and public hashing. A reserve distribution absorbs the corrections. The converse averages over complex frames, identifies the polynomial action and proves locality with angular differences. Averaging over phase allows the encoder and decoder to depend on the representative of a ray. These choices give a separate proof of both parts of the manuscript theorem.

## Reproduce

Use elan, Lean 4.35.0 and Mathlib v4.35.0. From this directory run

    lake exe cache get
    lake build Solution
    lake env lean -DwarningAsError=true Audit.lean
    lake build Challenge

Challenge emits two expected placeholder warnings. The [audit](Audit.lean) imports only Solution. All 542 audited declarations use only propext, Classical.choice and Quot.sound. Local proof checking and external registry review are separate steps.

## Attribution

AI systems contributed substantially to the research, writing, Lean proofs and checking. See [formalization.yaml](formalization.yaml) for scope and provenance. This repository is licensed under [Apache-2.0](LICENSE).
