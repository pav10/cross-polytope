# REFERENCES (what each is used for; PDFs are in the claude.ai Project "Cross-polytopes")

| reference | used for | in project |
|---|---|---|
| Minkowski; Mahler selection; van der Corput (Cassels, *Geometry of Numbers*; Gruber–Lekkerkerker, Ch. 5 "Some Methods") | Cor 1.4, Thm 4.1, finiteness in Thm 1.7, Cor A.2 | Ch. 5 PDF |
| Swinnerton-Dyer, Proc. Camb. Phil. Soc. 49 (1953) 161–162 | classical form of Thm 5.1 (≥ n(n+1)/2 minimal pairs at a critical lattice) | — |
| Miller, *On the kissing number of the cross-polytope*, arXiv:2501.09245 | Thm 5.3: ≤ 20 minimal pairs (A5) | yes |
| Miller, ℓ¹ theta functions / Rayleigh fading wiretap | origin of the lattice L₄ (now known not optimal) | yes |
| Miller, *Lattices and packings of convex bodies*, doctoral thesis, Aalto 147/2025 | §3.2.7: the lattice L₄ = Λ_ζ/2 itself, local criticality stated, Conjecture 3.2.1 (global optimality); Prop 3.2.10: eutaxy for polytopes | — (aaltodoc.aalto.fi) |
| Bantegnie, Canad. J. Math. 17 (1965) 725–730 (`surlindice…octaedre.pdf`) | index of admissible superlattices. In `data/strata.json` the maximum is 16 for cyclic Γ/ℤ⁴ (as in Table 1 of Wang–Xiang–Zhang, arXiv:2612.28385) and 18 overall [P+C]; Bantegnie's own statement is still to be read | yes |
| Brunngraber; Wolff; Mordell (6 clean types) | classical clean frames; re-certified exactly by the audit (54 superlattices) | — |
| Fields (1979, 1980), Fields–Nicolich (1980) | fragile/stable lattice packings, perfection–eutaxy analogues (method background) | yes |
| Betke–Henk, *Densest lattice packings of 3-polytopes* | the dim-3 algorithm (contact/face enumeration + critical points) that Stages A–B generalise; octahedron 18/19 | yes |
| Minkowski (octahedron), `latticeoctahedra.pdf`, `latticetetrahedra.pdf` | dim-3 known answers for validating Δ₃ tools | yes |
| Heller, Pacific J. Math. 7 (1957); Oxley, *Matroid Theory* | unimodular-system facts used in THEORY §6 | — |
| Bochnak–Coste–Roy, *Real Algebraic Geometry* §9.6 | algebraicity / finiteness of critical values (Thm 9.1) | — |
| Heiskanen (2025) thesis | background on ℓ¹ lattice packings | yes |
| External audit note (`docs/audit_note.tex`, `data/audit_certificate.json`) | Thm 1.1, 1.4–1.6, finite test (clean case) | yes |
| msolve (Berthomieu–Eder–Safey El Din) | recommended engine for Stage B2 at dim A = 5, 6 | — |
| Zaslavsky, *Facing up to arrangements*, Mem. AMS 154 (1975) | number of regions = Σ \|μ\| over the intersection lattice; used per flat in the covector certificate of B1 (STATUS §3, Lemma B.3) | — |
