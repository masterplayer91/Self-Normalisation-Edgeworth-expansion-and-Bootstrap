# Verification of the 17 December 2026 Lean sources

**GitHub Actions completed a clean build on Ubuntu 24.04 with Lean 4.19.0.** The run took 4 hours 26 minutes. The runner used the upstream mathlib cache for external dependencies and compiled every project module from source. All nine external Git revisions matched the manifest, including mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

The source inventory below identifies the tested proof files independently of Git history. The publication changes affect the README, licence and verification documentation. The Lean files, build configuration, checks and workflow are unchanged.

| Check | Outcome |
|---|---|
| Project modules with compiler traces and outputs | 4,261 of 4,261 |
| Default build and second pass with rebuilding disabled | Both passed |
| Mapped declarations resolved in their defining modules | 188 of 188 |
| Theorem dependency audits | 11 of 11 passed |
| Compiler warnings | 1,242 in 631 files, with no proof placeholder warnings |
| Comparison with the previous local build | All 4,261 project source hashes and compiled Lean object hashes matched |

## Audit coverage

The union of the import graphs covers all 4,261 project modules. A module may occur in more than one graph. Counts include generated declarations. All eleven audits reported only `propext`, `Classical.choice` and `Quot.sound`.

| Entry point | Project modules | Theorem declarations |
|---|---:|---:|
| `Section2_Index` | 358 | 4,666 |
| `Corollary26FinalAudit` | 448 | 5,424 |
| `Names` | 359 | 4,666 |
| `Section3_Statements` | 1,121 | 8,743 |
| `Proposition47` | 282 | 4,391 |
| `OrdinaryWildThreeHalves` | 1 | 1,447 |
| `SelfNormalized.Section840Theorem42` | 437 | 2,939 |
| `SelfNormalized.Section822Theorem43` | 1,458 | 15,943 |
| `SelfNormalized.Section829Pointwise` | 1,833 | 17,776 |
| `Verified44` | 1,277 | 8,296 |
| `Wild45` | 69 | 777 |

For Theorem 4.4, [Verified44.lean](../Proofs/Verified44.lean) checks the observed and fitted low-frequency estimates and both `HD44.theorem_4_4_growing` and `HD44.two_run_coverage`. The [expanded statement](../Proofs/HD44/XFinal.lean#L30) chooses the constant before the sample size, dimension and standardized row law. The [two-run decision](../Proofs/HD44/Experiment.lean#L31) uses both conditional quantiles on the same rows.

## Identify the tested inputs

The [source inventory](sources.tsv) lists the SHA-256 digest of each Lean module. The [declaration index](declarations.tsv) records source locations. From the project root, run `python3 scripts/audit.py` and compare the digests of the following files with the table.

| File | SHA-256 |
|---|---|
| `docs/sources.tsv` | `a906b853911a33376f837dc7ee026f1e5f9b7224f2e4f05787209d66b2519413` |
| `docs/declarations.tsv` | `5694a8e487eb9892dd8e48f060e826c330e3462360ec08a4648cbcb693408c6c` |
| `lean-toolchain` | `55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea` |
| `lakefile.toml` | `144feaabfcd888226b76423dc62c52f5a3eb710d634d3e51f79abd4d91cfddc3` |
| `lake-manifest.json` | `68393784a0f9f6acf11268e3f5945de15deb7e7f2a412cf32e540461609fce21` |
| `scripts/roots.txt` | `2b609231000266df8a5fd2260b94dd90fd226b0885c20b25657a53f56fd5c729` |
| `scripts/Audit.lean` | `4f9519dd04939200385516964c1d21feea25742c2cf8ae5d3e9aad2494b0a104` |
| `scripts/audit.py` | `ce431d9ea217819dfc924a06009da2fe47b60179c08fdea3b66d09b3cbc08ba2` |
| `scripts/check.sh` | `ec2ae2cf02d8a5429d20e645eecc5d06fcd5ae068479793f5ddea277a2d755c2` |
| `scripts/ci.py` | `12fee6e4cc1b1b5b99fcbd90eedacbc0cb7545540bcc72d30f8b7424df1b1d88` |
| `.github/workflows/lean-fresh-clone.yml` | `471c4bd863936e4c91c79867a750eb993e164f82496df57d4e958dfae374574e` |

The SHA-256 digest of the runner's `modules.tsv` was `caca685bc57751ee567df32d1bfc175a6813be843c15afff325b85ec5917a61e`. The digest of `audit.log` was `25a05db0b5379adc60026cd16f449e5aee865475fc57486716d99ee6d950d936`. A later run may use a different file order or emit different diagnostics. The [reproduction instructions](../README.md#reproduce-the-build) describe how to run the checks.
