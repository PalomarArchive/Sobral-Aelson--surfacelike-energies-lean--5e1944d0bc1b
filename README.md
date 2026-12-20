# On the regularity of minimizers arising from singular minimal surface-like energies

[![Verify](https://github.com/Sobral-Aelson/surfacelike-energies-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/Sobral-Aelson/surfacelike-energies-lean/actions/workflows/verify.yml)
[![Comparator](https://github.com/Sobral-Aelson/surfacelike-energies-lean/actions/workflows/comparator.yml/badge.svg)](https://github.com/Sobral-Aelson/surfacelike-energies-lean/actions/workflows/comparator.yml)

**Aelson Sobral, Eduardo V. Teixeira and José Miguel Urbano** are the authors of the paper and its Lean 4 formalization.

Aelson Sobral is the sole maintainer of the formalization.

[Blueprint (PDF)](blueprint/blueprint.pdf) · [Offline reader](blueprint/blueprint.html) · [Theorems](#from-the-paper-to-lean) · [Build and verify](#build-and-verify) · [Palomar comparison](#palomar-comparison) · [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md)

How fast can a minimizer grow away from its zero set when the potential becomes singular near zero? Consider the energy

$$
\mathcal J(u;U)=\int_U \left(\tfrac12 |Du|^2+\sigma(u)\right)\,dx.
$$

Suppose the potential satisfies [assumption A](SurfaceEnergies/Frozen/AdmissibleAt.lean) and $u$ is a nonnegative local minimizer on the unit ball. [Theorem 3.1](SurfaceEnergies/Frozen/UniversalRegularity.lean) gives a continuous representative on the quarter ball. Its [modulus of continuity](SurfaceEnergies/Frozen/HasModulus.lean) depends on a weighted integral of the potential. Two examples show how the singularity affects regularity.

- **Negative powers.** When $\sigma(t)=t^{-\gamma}$ for positive $t$ and vanishes otherwise, with $0\lt\gamma\lt 2$, the [minimizer is Hölder continuous](SurfaceEnergies/Analysis/PowerMinimizer.lean) with exponent $2/(2+\gamma)$.
- **Truncated logarithm.** Take $\sigma(t)=\log(1/t)$ for $0\lt t\lt 1$ and zero elsewhere. In the setting of [Theorem 5.1](SurfaceEnergies/Frozen/NoLinearGrowth.lean), the ratio of the minimizer to its distance from the free boundary is unbounded in every neighborhood of each interior free-boundary point. Yet [Theorem 5.2](SurfaceEnergies/Frozen/LogLipschitz.lean) gives the interior modulus $r\log(e/r)$.

## From the paper to Lean

All eight numbered results have proofs, including the two remarks. Follow the links to the exact statements in the `SurfaceEnergies` namespace and to the modules that prove them.

| Paper | Result | Lean statement | Proof |
| --- | --- | --- | --- |
| Lemma 2.1 | Dirichlet energy identity | [`replacement_energy_identity`](SurfaceEnergies/Frozen/ReplacementEnergyIdentity.lean) | [Energy gap](SurfaceEnergies/Providers/ReplacementEnergyIdentity.lean) |
| Lemma 2.2 | Decay of gradient oscillation | [`oscillation_decay`](SurfaceEnergies/Frozen/OscillationDecay.lean) | [Harmonic decay](SurfaceEnergies/Providers/OscillationDecay.lean) |
| Theorem 3.1 | Universal modulus of continuity | [`universal_regularity`](SurfaceEnergies/Frozen/UniversalRegularity.lean) | [Pointwise estimate](SurfaceEnergies/Providers/UniversalRegularity.lean) |
| Remark 3.1 | Half-Hölder continuity and local uniform precompactness | [`holder_and_precompact`](SurfaceEnergies/Frozen/HolderAndPrecompact.lean) | [Compactness](SurfaceEnergies/Providers/HolderAndPrecompact.lean) |
| Remark 3.2 | Exponent range for the comparison barrier | [`exponent_range`](SurfaceEnergies/Frozen/ExponentRange.lean), [`barrier_not_mem`](SurfaceEnergies/Frozen/BarrierNotMem.lean) | [Admissibility](SurfaceEnergies/Providers/ExponentRange.lean), [necessity](SurfaceEnergies/Providers/BarrierNotMem.lean) |
| Theorem 5.1 | Failure of linear growth at the free boundary | [`no_linear_growth`](SurfaceEnergies/Frozen/NoLinearGrowth.lean) | [Local ratios](SurfaceEnergies/Providers/NoLinearGrowth.lean) |
| Lemma 5.1 | Alternative for the scaled problem | [`small_or_bounded_gradient`](SurfaceEnergies/Frozen/SmallOrBoundedGradient.lean) | [Scaling argument](SurfaceEnergies/Providers/SmallOrBoundedGradient.lean) |
| Theorem 5.2 | Log-Lipschitz continuity | [`log_lipschitz`](SurfaceEnergies/Frozen/LogLipschitz.lean) | [Iteration](SurfaceEnergies/Providers/LogLipschitz.lean) |

The [blueprint](blueprint/README.md) follows 16 definitions and 28 theorem statements, including the numbered results, supporting estimates and equivalent formulations. To use its interactive edition, download [blueprint.html](blueprint/blueprint.html) and open it locally. It includes the PDF, dependency diagrams, Lean declarations and proofs.

A good starting point is the [unique Dirichlet solution](SurfaceEnergies/Frozen/ExistsUniqueReplacement.lean) on translated balls in every dimension $n\ge 1$. It defines [`harmonicReplacement`](SurfaceEnergies/Frozen/HarmonicReplacement.lean). The [characterization](SurfaceEnergies/Frozen/IsReplacementIffEqHarmonicReplacement.lean) gives versions of [Lemma 2.1](SurfaceEnergies/Frozen/HarmonicReplacementEnergyIdentity.lean) and [Lemma 2.2](SurfaceEnergies/Frozen/HarmonicReplacementOscillationDecay.lean) for that operator.

The [examples](SurfaceEnergies/Examples) include a [tent function](SurfaceEnergies/Examples/Tent.lean), [tangent balls for affine data](SurfaceEnergies/Examples/AffineBalls.lean), [contact at the cutoff](SurfaceEnergies/Examples/FullContact.lean) and a [positive affine solution](SurfaceEnergies/Examples/PositiveLog.lean). The last example has empty free boundary. It tests the logarithmic estimates without asserting that a free boundary must exist.

## Errata and deviations

| Source | Errata | Grouped deviations |
| --- | ---: | ---: |
| Sobral–Teixeira–Urbano | 0 | 9 |

The [detailed record](docs/ERRATA-AND-DEVIATIONS.md) identifies the manuscript by its checksum and explains the differences in scope, conventions and proof methods.

- [Local minimality](SurfaceEnergies/Frozen/LocalMinimizer.lean) uses local Sobolev membership and comparison on relatively compact open sets. Competitors may have either sign.
- Theorem 3.1 uses the $L^2$ norm of the **gradient** on $B_{3/4}$. Theorem 5.2 uses the $L^2$ norm of the **function** on the same ball. Both estimates remain finite without a global Sobolev assumption.
- The [local form of Theorem 5.1](SurfaceEnergies/Supporting/UnboundedFreeBoundaryRatio.lean) proves the unbounded ratio in every neighborhood. The necessity statement in Remark 3.2 concerns the specific barrier used in the proof.

## Build and verify

Install Git and [elan](https://github.com/leanprover/elan). Then clone the repository and build the library.

```sh
git clone https://github.com/sobral-aelson/surfacelike-energies-lean.git
cd surfacelike-energies-lean
lake exe cache get
lake build
```

`lake exe cache get` obtains precompiled dependencies and can be skipped if the pinned dependencies are already built. The default build checks **all 282 library modules**, including the examples. The [toolchain](lean-toolchain) selects Lean **4.35.0**. The [Lake configuration](lakefile.toml) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the [nine-package lockfile](lake-manifest.json) in place.

### Use a theorem

The [entry module](SurfaceEnergies.lean) collects definitions. Import a result’s module directly to use its proof.

```lean
import SurfaceEnergies.Frozen.UniversalRegularity
import SurfaceEnergies.Frozen.NoLinearGrowth
import SurfaceEnergies.Frozen.LogLipschitz

#check SurfaceEnergies.universal_regularity
#check SurfaceEnergies.no_linear_growth
#check SurfaceEnergies.log_lipschitz
```

### Optional checks

Python 3.10 or later runs the checks below using only its standard library. Run them after the build on the unchanged release.

```sh
python3 -B scripts/verify.py
python3 -B scripts/verify.py --replay
python3 -B blueprint/build.py --check
```

1. The [verifier](scripts/verify.py) checks release inputs, dependency revisions, compiled modules and proof references. It audits all **1,016 declarations**, including private ones. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. The two libraries contain no placeholders or added axioms. The [interface tests](tests/Interfaces.lean) check the equations for 16 definitions and eight imported background notions, plus all 28 theorem types.
2. The separate replay runs Lean’s `leanchecker` with one worker. It requires each of the 282 modules exactly once and checks for changes to its inputs. Lean and the compiled external dependencies are trusted. This step can take several minutes.
3. The blueprint check compares both editions with the [declaration index](blueprint/lean_decls) and public Lean sources. Only [regeneration](blueprint/README.md) requires TeX and Node.js.

The [ASU library](ASU) supplies Sobolev and harmonic estimates from the formalization of *Borderline regularity for degenerate variational problems with nondifferentiable potentials*. Its 86 selected modules are included here. No second research repository is needed.

## Palomar comparison

The [Comparator configuration](comparator.json) selects ten statements covering all eight numbered results. Remark 3.2 has two parts. Theorem 5.1 includes both the paper's half-ball assertion and the [stronger result in every neighborhood](SurfaceEnergies/Supporting/UnboundedFreeBoundaryRatio.lean). The [metadata](formalization.yaml) describes the hypotheses, source correspondence, conventions and review.

[Challenge.lean](Challenge.lean) imports only Mathlib. Its ten deliberate `by sorry` bodies mark the statements to check. [Solution.lean](Solution.lean) proves each statement by applying the corresponding library theorem. Both modules give the same 21 definitions in the `SurfaceEnergies.Palomar` namespace and its `ASU` subnamespace. They compile separately and share declaration names, so import **only one** at a time. Neither is part of the default build.

After building the libraries, run the following checks with Python 3.10 or later and [PyYAML](https://pypi.org/project/PyYAML/) installed.

```sh
lake build Challenge Solution
python3 -B scripts/check_submission.py
```

The ten warnings in Challenge are expected. The [submission check](scripts/check_submission.py) compares the signatures with the source files, checks selected metadata fields and asks Lean to verify all 21 definition equalities and the axioms of the ten proofs.

On Linux with Bubblewrap and user namespaces available, run the sandboxed comparison from the repository root.

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator.json
```

The manual [Verify workflow](.github/workflows/verify.yml) runs the library checks, kernel replay, blueprint checks and submission checks. The manual [Comparator workflow](.github/workflows/comparator.yml) also requires con-ron and NanoDa to accept the proof export. [Palomar](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) runs its own verification and editorial review.

## Citation and license

Please cite the paper and the revision of this formalization that you use. [Citation metadata](CITATION.cff) gives the two credits separately. The Lean formalization and blueprint were developed with assistance from OpenAI Codex.

The original code and blueprint are available under the [Apache License 2.0](LICENSE). See the [notices](NOTICE.md) for reused material and attribution. The manuscript is not included.
