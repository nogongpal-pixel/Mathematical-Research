# Hsu–Yao 1.5 and 1.6

**Model ID:** GPT-6 (exact ID unavailable)

This work concerns [Hsu and Yao, *Schwartz spaces on L-monoids: non-Archimedean*, arXiv:2607.28507v2, p. 4](https://arxiv.org/pdf/2607.28507v2#page=4). The version matters. Read §2.9 for (G), §4.3 for the spectral definition and §7 for the monoid. The input PDF has SHA-256 `fdda2598a163101779203946763fd13627979fc3aa5d4b256e746135cc7bfc17`. The base repository revision is `ebbdf86d22e05e749248b1baa2ac1cdb22ecfc73`.

* **Locality (1.5).** For every permitted datum, every locally constant complex function on the monoid preserves the Schwartz space under pointwise multiplication on the group. The multiplier need not have compact support. The field is non-Archimedean.
* **Central twist (1.6, restated as 7.4).** Test whether, for each datum, there is a unique central twist placing the restrictions of all compactly supported locally constant functions on the monoid in the spectral space. Inverting the twist reverses which side of the inclusion is twisted. An example excluding every such character in either convention suffices for a negative answer. Assumption (G) imposes a degree-one grading. It does not impose irreducibility.

We use the usual split torus correspondence and the actual local factors in §4.3. The definition of the Schwartz space includes a test for every inducing datum, so failure of one torus test suffices to exclude membership. The term “pure kernel” in this project requires source-level theorem checks and kernel replay with explicit dependencies. Each formal result must be read at its actual type. An algebraic obstruction extracted from a zeta integral still needs the integration and representation-theoretic steps.

## Which assumptions are used

HY §2.9 (LLC5) refers to **any** representation of the Weil form of the L-group. This cannot be taken literally without a restriction. Inflate a nonquadratic unramified unitary character of the Weil group, for example one taking a primitive cube root of unity on Frobenius. Since a parameter projects to the Weil coordinate, composition with the contragredient parameter still gives the same character, whereas dualizing the composite inverts it. These differ. We use the concrete factors in the stated examples and list the needed analytic inputs separately. The obstruction in [CentralTwist.md](CentralTwist.md) works for any completion of the spectral tests containing the specified minimal torus tests, regardless of the other tests. It does not derive a conclusion by assuming the inconsistent universal duality condition.

The source check verifies statements and conventions, not every proof in HY. In particular the proof of Lemma 4.12 describes the open dominant chamber as positive. A central power has zero pairing with simple coroots, so the strict chamber in positive semisimple rank does not satisfy Definition 2.6 (C2). Appendix H of the article supplies a separate argument for support under the stated spectral conventions and standard Plancherel inputs. The argument for 1.6 uses no such support theorem.
