# Dependencies

Lean 4.34.1 is the compiler and standard library. Mathlib is the only external
package declared in `lakefile.toml`. The complete Lake lock includes Mathlib and
its eight transitive dependencies:

| Package | Relationship | Pinned commit |
| --- | --- | --- |
| mathlib | Direct | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| aesop | Via Mathlib | `355695d523e41d0554926416cba2a2b3544fbbc9` |
| batteries | Via Mathlib | `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` |
| Cli | Via Mathlib | `e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204` |
| importGraph | Via Mathlib | `e928b72544873815af278d38681b31c0293588e3` |
| LeanSearchClient | Via Mathlib | `ddf04cf3949fa556442341e87d47f9f6e6074707` |
| plausible | Via Mathlib | `118aa17ee84656b8bd727fef7c458ee8c833385c` |
| proofwidgets | Via Mathlib | `106ff4fafc74ef4ac99d81dbf3ab399118f497a5` |
| Qq | Via Mathlib | `6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259` |

The exact repository URLs and dependency metadata are in
[`lake-manifest.json`](../lake-manifest.json). The package checkout identities
used for verification are recorded in [`dependencies.json`](../verification/dependencies.json).
Each dependency retains its own upstream license and notices. Dependencies and
compiled caches are downloaded by Lake and are not bundled in the source archive.

## Local adaptations

Four source modules include adaptations from DifferentialGeometry. They are
compiled as part of YAND. The [source and license notes](../THIRD_PARTY.md)
identify each module and its provenance.

## Reproducible builds

Keep the [toolchain](../lean-toolchain), [Lake configuration](../lakefile.toml)
and [manifest](../lake-manifest.json) together. Run `lake exe cache get` from
the repository root to fetch the pinned dependencies and the Mathlib cache.
Running `lake update` can change the dependency lock.
