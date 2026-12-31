# Conditional bounds for multirow SRAM reads with a current-limited bit-line clamp

[Read the paper](paper.pdf) · [TeX source](paper.tex) · [Literature and scope](PRIOR.md) · [Exact read margins](data/margins.csv)

**Conditional read guarantee.** With the specified cell, charge budgets, timing and restart conditions, the stated feedback laws with a 3.300 mA evaluation cap per line suffice for any one to four rows on matched two-tap lines through 20 Ω. The first ideal observation is at 80 ps. Restore for at least 40 ps after deselection. A particular five-row input under sustained drive rules out the joint voltage guard by 434 ps for any policy with that cap, a continuing solution and the same charge stores. Five at 80 ps is unresolved.

The paper brings together the public [read proofs](https://github.com/dIHlHIb/sram-hold-charge-certificate/tree/697f68dbf864b1531eab8fba791ee639aa5974ca) and [write and current-margin proofs](https://github.com/dIHlHIb/sram-write-cycle-device-margins/tree/f958d9c9097e5856738df799c8d2fe1decbb8ebb). It computes how the five-row exclusion changes with the allowed current intervals. With 3% wider line bounds and the separate fast storage premise, the same cut gives 1171 ps. The 30 ps write plateau needs actual voltage bands at the cell. Its finite drivers use equipotential lines. No read-to-write handoff, loaded sensing, measured performance, silicon or yield claim follows.

**AI use.** The proofs, programs and text were produced with extensive use of AI systems. Independent AI reviews re-derived parts of the underlying proofs. The manuscript also underwent an adversarial self-review. No human expert or journal has reviewed it.

## Check the numbers

From this directory run

~~~sh
python3 check.py
~~~

Use Python 3.10 or later with assertions enabled. Only the standard library is needed. The checker reads the small saved files here. It downloads nothing and does not execute upstream code. Use `--inventory` to print the ordered numbers. To compare against existing local copies of the two pinned revisions, run

~~~sh
python3 check.py --sources READ_ROOT WRITE_ROOT
~~~

The last option checks the byte digests of the input files and the positions of the contract excerpts in `data/sources.json`. H denotes the read repository and W the write repository. Two displays differ from the linked snapshots. In `margins.csv` the percentage column rounds down. The exact fractions are unchanged. Coverage endpoints give exact binary64 values. The levels and port table agree between packages. The full-precision coverage and corrected margin table match the companion editions identified by digest in `check.py`. The checker accepts the pinned source digests and the listed companion digests, and checks the same contract phrases and storage summary. The selected residual file restates the read probe's tests. Its charge bounds and clipping implication still require that device check.

## Reading the audit

| Paper | Evidence and checks |
|---|---|
| Decision and model | Contract anchors, load corners, mismatch, clock, command, threshold differences and filter bandwidth |
| Cell and fixed delay | Port endpoints, levels, positive phase summaries, inverse gap and charge calculations, both return signs, every split and the full rational low-flag grid |
| Current margins | All 17 saved fractions, their binding arithmetic and printed downward truncations. For the long pole the checker reconstructs the binding box, approach graph and log chord |
| Converse | Raw charge spans and supports, saved whole-line reserves, three strict exclusions, adjacent deadlines and the leaf charge deficit |
| Write | Integer levels, recorded contacts, voltage bounds, first crossing from the initial rails, address handoffs, both driver calculations and the nonwrite |
| Floating read | Exact timing fractions on both sides of the packet-count change and the adverse upper bound |

The paper has 51 tagged blocks. The checker compares 631 ordered numeric tokens, including 269 decimals. It also checks written counts such as the range of selected rows. This count includes indices, algebra and some typesetting literals. The edition digest separately covers signs, words, diagram code, link targets and everything outside the groups. Numerical tests reject six changed values and a change from four to five in prose before the digest test. A sign change is rejected by the digest. A separate control weakens a write drift to 49 nA. Source changes require reviewing the relevant comparisons and updating the edition pin. The checker does not parse mathematical meaning. Run `python3 check.py --pdf` to verify the digest of the inspected PDF. Its nine pages were checked against the source for all decimal values and digit counts by page, and the set of 37 link targets. A locally typeset PDF can have a different digest.

The audit verifies reported numbers against the saved results. It does not reconstruct every nonbinding inequality of the widening search. The [upstream margin program](https://github.com/dIHlHIb/sram-write-cycle-device-margins/tree/f958d9c9097e5856738df799c8d2fe1decbb8ebb/margins) performs the full search comparison, including integer response bounds. The ledger tests assume their coverage and current enclosures. The binary64 levels are read back exactly as fractions. No Lean build, model card evaluation, proof of trajectory existence or validation against a device is performed by this checker.

## Build and reuse

With a populated Tectonic cache, run `tectonic -C paper.tex`. The diagram is native TeX. A fresh PDF may have different metadata.

Author **dIHlHIb**. [MIT](LICENSE) covers the checker and numerical data. The paper, this guide and literature notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This edition adapts and combines the author's two linked packages and adds the moving deadline calculation and numerical audit. No external device card or third-party article is distributed.

