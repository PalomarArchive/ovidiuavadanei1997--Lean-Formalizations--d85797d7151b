# Palomar comparison package

This candidate supplies the statement and solution interface required by
[Palomar's contribution policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).
It is not a registry acceptance record. The final sandboxed run requires Linux.

## Files and scope

- [Challenge.lean](../Challenge.lean) contains all nine public theorem statements,
  all eight approved source-facing definitions, the explicit curl linear map,
  and two fully proved partial-derivative helpers. It imports only Mathlib.
- [Solution.lean](../Solution.lean) publicly imports the complete proof library,
  exporting the same qualified names in a separate environment.
- [comparator.json](../comparator.json) lists the nine target theorems and permits
  only `propext`, `Classical.choice` and `Quot.sound`.

The nine `sorry` occurrences in Challenge are deliberate comparison targets.
No production module or Solution imports Challenge. There are no admitted
proofs in the proof library, and no holes in the Challenge definitions or helpers.

`definition_names` is deliberately empty: Lake Comparator uses that field to
exempt selected definition bodies from comparison. Here the mathematical
definitions are reached through the theorem types and their complete bodies
must match. The small statement file does not assume flow properties, transport,
estimates, local existence or continuation that belong in the proofs.

The Challenge has 501 physical lines and is below the 100 KiB limit. It exceeds
Palomar's 300-line review-warning threshold; the complete coherence predicates
are included to make the mathematical meaning visible. One configuration covers
all nine theorems, so this is one proposed registry entry.

The Challenge reproduces the production modules' elaboration context with local
priorities for existing Mathlib instances and a local simplifier adjustment.
At the original definition-module boundaries it clears only Lean's transient
auxiliary-proof reuse cache, so generated helper names also agree. These setup
commands leave the literal mathematical declarations and helper proofs unchanged;
all generated declarations still undergo ordinary kernel checking. No definition
body is exempted from the comparison. This matters because Comparator checks
exported terms and their dependencies more strictly than Lean definitional equality.

## Run locally on Linux

First run the ordinary verification commands in the README. Install bubblewrap
and enable unprivileged user namespaces as appropriate for the Linux host. Then:

```sh
python3 scripts/verify_comparator.py
```

The script runs the toolchain's sandboxed `lake comparator`, with its bundled
NanoDa and Con-Ron checkers and Lean's default kernel. Con-Ron uses two workers,
matching the published Palomar runner convention. No sandbox bypass or weakened
axiom allowlist is used. A failure overwrites any previous passing result.
Logs are in `.verification/comparator.log` and
`.verification/comparator-result.json`.

This local workflow reproduces the comparison and kernel checks. Palomar runs
its own protected intake pipeline on a pinned public commit; a successful local
or GitHub run does not itself register the project.

## Manual GitHub Actions

The accompanying upload bundle includes two files for the **repository root**:

```text
.github/workflows/clock-barrier-build.yml
.github/workflows/clock-barrier-comparator.yml
```

The workflows use the existing nested project directory, run on Ubuntu 24.04,
check the file inventory, and upload logs as artifacts. The build workflow runs
all production builds, exact type checks, definition equations, axiom audits and
compiled proof-route checks. The comparator workflow runs the separate
statement comparison and independent kernels. Both are manual-dispatch drafts.

After uploading the complete candidate and the root workflow files to the
default branch, open **Actions**, select each workflow, choose **Run workflow**,
and select the same branch/revision for both. Both runs must finish successfully
on that exact commit before claiming the Linux checks passed.

The bundle also includes an Apache-2.0 `LICENSE` for the repository root, as
required for a nested Palomar project. The nested project license and all
third-party notices remain in place. The manuscript is separately licensed.

For eventual intake, use the public repository URL and the full checked commit
SHA. Select the nested project directory and its `comparator.json` and
`formalization.yaml`. Publication and registry submission are separate actions.
