# Acknowledgements and notices

Aelson Sobral, Eduardo V. Teixeira and José Miguel Urbano are the authors of *On the regularity of minimizers arising from singular minimal surface-like energies* and its Lean 4 formalization. Aelson Sobral is the sole maintainer of the formalization and the author of the blueprint.

The original software and blueprint are available under the [Apache License, Version 2.0](LICENSE). The mathematical papers and their figures retain their own rights. The manuscript is not distributed here.

## The ASU library

The [86 modules in ASU](ASU) come from [revision 93fbea6d](https://github.com/sobral-aelson/borderline-degenerate-lean/tree/93fbea6d4e988b8c0703a4e27575ca0a3335aa57) of Aelson Sobral’s Lean formalization of *Borderline regularity for degenerate variational problems with nondifferentiable potentials*, by Hanan Albarqi, Aelson Sobral and José Miguel Urbano. The [source map](licenses/sources.json) distinguishes 43 unchanged files from 43 adaptations, including files with editorial changes only. Modified files carry notices. The [verifier](scripts/verify.py) and the blueprint’s [print layout](blueprint/src/blueprint.tex) also adapt material from that release under Apache-2.0.

- The [Sobolev estimates](ASU/Analysis) and [harmonic estimates](ASU/Harmonic) are adapted to include dimension one. Several proofs take the test-function Poincaré inequality as an input. [PoincareBall](SurfaceEnergies/Analysis/PoincareBall.lean) supplies it on every ball of positive radius with constant $2R$. The selection also narrows imports and omits unused comparison arguments.
- The [STU background](ASU/Background/STU) comes through ASU from the formalization of *Qualitative-to-quantitative regularity for degenerate equations* by Aelson Sobral, Eduardo V. Teixeira and José Miguel Urbano.
- [Energy](SurfaceEnergies/Analysis/Energy.lean) adapts changes of representatives from ASU. [ReplacementDecay](SurfaceEnergies/Analysis/ReplacementDecay.lean) and [ReplacementMinimum](SurfaceEnergies/Analysis/ReplacementMinimum.lean) specialize the harmonic and comparison arguments to exponent two. [BarrierTrace](SurfaceEnergies/Analysis/BarrierTrace.lean) uses ASU’s bounded multiplier argument.

## Third-party contributions

**PDEAtlas Team, copyright 2026.** [LocalHessian](ASU/Background/STU/Analysis/LocalHessian.lean) adapts material from [revision 53004362](https://github.com/lean-dojo/PDEAtlas/tree/5300436219a68f880bcf0f57e45d7e4ad179e660). [SmoothTranslationEstimate](ASU/Background/STU/Analysis/SmoothTranslationEstimate.lean) retains the segment estimates from [revision 69b65dd0](https://github.com/lean-dojo/PDEAtlas/tree/69b65dd04186182aa355898ce14a82f2ba3a8834). [WeakHessianCompactness](SurfaceEnergies/Analysis/WeakHessianCompactness.lean) adapts the weak compactness argument from the same revision through ASU’s Hilbert space specialization. See the [Apache license](licenses/PDEAtlas-APACHE-2.0.txt) and [PDEAtlas notice](licenses/PDEAtlas-NOTICE.txt). This selection excludes the modules listed as exceptions in the notice.

**Scott Armstrong and Julia Kempe, copyright 2026.** The [differentiation argument on balls](ASU/Analysis/ScalarDifferentiation.lean) credits the Campanato estimates in [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi/tree/4c1b3077d3782b24065184df4ba59501b2e56fc7). Please cite [*Formalization of De Giorgi–Nash–Moser Theory in Lean*](https://arxiv.org/abs/2604.05984). The [Apache license](licenses/DeGiorgi-APACHE-2.0.txt) accompanies this material.

**Blueprint and build tools.** The offline reader embeds KaTeX 0.16.22 styles and fonts. Its [MIT license and copyright notices](blueprint/KATEX-LICENSE.txt) accompany the reader. The [JavaScript dependencies](blueprint/package.json) are used to regenerate the blueprint. [Mathlib and the other Lake dependencies](lake-manifest.json) retain their own licenses.
