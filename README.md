# Strict unimodality of the van der Pol amplitude

For the standard van der Pol equation, the limit-cycle amplitude has a single
strict maximum over positive damping. Its peak parameter belongs to the open
interval \((16/5,17/5)\). The mathematical proof also establishes the strict
first-derivative signs on both branches and the negativity of the second
derivative at the peak.

- [Lean main theorems](lean/Unimodality.lean) and [scope of verification](docs/VERIFICATION_SCOPE.md).
- [Exact arithmetic replay receipt](docs/EXACT_REPLAY_RECEIPT.json). [Read or cite the Zenodo preprint](https://doi.org/10.5281/zenodo.24857297).

The proof addresses [Liu and Zhuang's Conjecture 1.1](https://arxiv.org/html/2609.27305v2)
about the unique positive critical point.

## Exact arithmetic replay

Use Python 3.11 or later with its standard library. From the repository root,
run the manuscript's finite checks in a fresh work directory.

```sh
python -I -B verify_manifest.py
python -I -B reproduce.py --out ../vdp-exact-replay
```

The runner checks its source and data fingerprints, replays the weak and strong
certificates, and uses two exact implementations to check the 646 compact
parameter cells. It also checks the earlier global upper bound. The output
directory contains one log per invocation and a machine-readable receipt.

## Lean replay

The proof uses Lean 4.37.0-rc1 and the dependency lock in
[lake-manifest.json](lake-manifest.json). Install the pinned toolchain using
[elan](https://github.com/leanprover/elan). To provision dependencies from
the root of the checkout, run the following.

```sh
lake exe cache get
```

With these dependencies in .lake/packages, compile the packaged Lean proof
by running the following command from this repository.

```sh
python -I -B replay_lean.py --work ../vdp-lean-replay --jobs 4 --packed-replay --exported-deps
```

Use `--lean` and `--packages` to point to an existing installation and matching
cache. The replay validates the Lean compiler identity and all locked
dependency revisions. Its local import path consists of the freshly built
modules in the work directory and the locked dependency libraries. The work
directory can require tens of gigabytes and the full proof can take several
hours. Set `--jobs` according to available memory. To continue an interrupted
run, give the same `--work` argument and add `--resume`. The script checks saved
source identities and successful receipts before resuming.

The default replay assembles the data, arithmetic lemmas, and final declaration
for each certificate cell into one Lean compilation unit. It preserves the
declaration bodies and records the fingerprints of the individual packaged
sources. `--packed-replay` uses the kernel-checked integer packing lemma for
applicable flank arithmetic, preserving the cell data and `cell_ok`
conclusions. It is optional. Supply `--split-cells` in its place to compile
the individual files.

`--exported-deps` reduces memory use by resolving the exported Lean
interfaces of the pinned dependencies for modules that use that import
scope. Lean still checks the declaration bodies and the final theorem.

A successful Lean replay records all 646 cell theorems and the three final
declarations from `lean/Unimodality.lean` in `receipt.json`. The run is successful
when the script exits with status zero and prints its final PASS line. The
manifest and proof scripts use the Python standard library. The pinned
compiled dependencies must match the host and toolchain.

## Attribution and license

See [licensing and attribution](LICENSE_AND_RIGHTS.md) for the software and dependency terms.
