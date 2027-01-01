# Hsu–Yao 1.5 and 1.6

**Model ID:** GPT-6 (exact ID unavailable)

This work concerns [Hsu and Yao, *Schwartz spaces on L-monoids: non-Archimedean*, arXiv:2607.28507v2, p. 4](https://arxiv.org/pdf/2607.28507v2#page=4). The version matters. Read §2.9 for (G), §4.3 for the spectral definition and §7 for the monoid. The input PDF has SHA-256 `fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17`. The base repository revision is `ebbdf86d22e05e749248b1baa2ac1cdb22ecfc73`.

* **Locality (1.5).** For every permitted datum, every locally constant complex function on the monoid preserves the Schwartz space under pointwise multiplication on the group. The multiplier need not have compact support. The field is non-Archimedean.
* **Central twist (1.6, restated as 7.4).** Test whether, for each datum, there is a unique central twist placing the restrictions of all compactly supported locally constant functions on the monoid in the spectral space. Inverting the twist reverses which side of the inclusion is twisted. An example excluding every such character in either convention suffices for a negative answer. Assumption (G) imposes a degree-one grading. It does not impose irreducibility.

We use the usual split torus correspondence and the actual local factors in §4.3. The definition of the Schwartz space includes a test for every inducing datum, so failure of one torus test suffices to exclude membership. The term “pure kernel” in this project requires source-level theorem checks and kernel replay with explicit dependencies. Each formal result must be read at its actual type. An algebraic obstruction extracted from a zeta integral still needs the integration and representation-theoretic steps.
