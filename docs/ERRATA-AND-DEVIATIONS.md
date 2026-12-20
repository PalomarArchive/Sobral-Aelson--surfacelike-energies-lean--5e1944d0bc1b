# Errata and deviations

The numbering follows the manuscript of *On the regularity of minimizers arising from singular minimal surface-like energies* by Aelson Sobral, Eduardo V. Teixeira and José Miguel Urbano (SHA-256 `98442d4c6a1fee9c4ced04c049000bc234d891f36ab699741d5f5e15f20c43b0`). We count a gap as an erratum only when the asserted step is false. Conventions, strengthened estimates and additional arguments for valid steps count as deviations. Each numbered entry counts once, including related proof details below. Editorial differences are excluded. No erratum affects [Theorem 3.1](../SurfaceEnergies/Frozen/UniversalRegularity.lean), [Theorem 5.1](../SurfaceEnergies/Frozen/NoLinearGrowth.lean) or [Theorem 5.2](../SurfaceEnergies/Frozen/LogLipschitz.lean). Their proofs use only `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| Sobral–Teixeira–Urbano | 0 | 9 |

## Sobral–Teixeira–Urbano

### Errata

None.

### Deviations

| # | Location | Main choice | Lean statement |
| --- | --- | --- | --- |
| 1 | §2, (2.1) | Local comparison and extended energy | [`local_minimizer`](../SurfaceEnergies/Frozen/LocalMinimizer.lean) |
| 2 | §2, Lemmas 2.1 and 2.2 | Unique Dirichlet solution | [`existsUnique_replacement`](../SurfaceEnergies/Frozen/ExistsUniqueReplacement.lean) |
| 3 | §3, assumption [A] | Explicit exponent | [`admissible_at`](../SurfaceEnergies/Frozen/AdmissibleAt.lean) |
| 4 | Theorem 3.1 | Interior gradient norm | [`universal_regularity`](../SurfaceEnergies/Frozen/UniversalRegularity.lean) |
| 5 | §3, (3.3)–(3.10) | Tangent balls and local estimates | [`gradient_estimates`](../SurfaceEnergies/Supporting/GradientEstimates.lean) |
| 6 | Remarks 3.1 and 3.2 | Compactness and barrier range | [`holder_and_precompact`](../SurfaceEnergies/Frozen/HolderAndPrecompact.lean), [`barrier_not_mem`](../SurfaceEnergies/Frozen/BarrierNotMem.lean) |
| 7 | Theorem 5.1 | Failure of linear growth at every scale | [`unbounded_free_boundary_ratio`](../SurfaceEnergies/Supporting/UnboundedFreeBoundaryRatio.lean) |
| 8 | Lemma 5.1 | The equation at the upper cutoff | [`scaled_comparison`](../SurfaceEnergies/Supporting/ScaledComparison.lean) |
| 9 | Theorem 5.2 | Interior norm of the function | [`log_lipschitz`](../SurfaceEnergies/Frozen/LogLipschitz.lean) |

1. **Section 2, (2.1). Local comparison.** The paper writes the comparison on open subsets of $\Omega$. Lean takes $u\in H^1_{\mathrm{loc}}(\Omega)$ and tests on every [open set with compact closure in $\Omega$](../ASU/Frozen/InteriorRegion.lean). This permits minimizers without finite global Sobolev norm. Competitors may have either sign and must satisfy $v-u\in H^1_0(U)$. The [energy](../SurfaceEnergies/Frozen/HasEnergy.lean) integrates $|Du|^2/2+\sigma(u)$ with respect to Lebesgue measure. It must be finite for $u$ on each such $U$. Competitor energies may be extended real, but the density must be measurable up to null sets and the integrals of its positive and negative parts cannot both be infinite.

2. **Section 2, Lemmas 2.1 and 2.2. Harmonic replacement.** In every dimension $n\ge 1$, [`H1`](../SurfaceEnergies/Frozen/H1.lean) pairs a scalar $L^2$ class with its distributional gradient. The [scalar class determines the pair](../SurfaceEnergies/Supporting/H1Ext.lean). The [zero trace condition](../SurfaceEnergies/Frozen/ZeroTrace.lean) uses simultaneous approximation of both components by a smooth compactly supported test and its gradient. Lean proves unique solvability on every translated ball of positive radius before defining [`harmonicReplacement`](../SurfaceEnergies/Frozen/HarmonicReplacement.lean). Its [characterization](../SurfaceEnergies/Frozen/IsReplacementIffEqHarmonicReplacement.lean) identifies the two replacement symbols in (2.2) with the same solution. Each lemma has two versions, one exhibiting the unique solution and one evaluating the operator. In [Lemma 2.2](../SurfaceEnergies/Frozen/HarmonicReplacementOscillationDecay.lean) a single replacement works for all $0\lt r\le R$ with one $C(n,\beta)$.

3. **Section 3, assumption [A]. Potential class.** Although the introduction and §2 emphasize unbounded potentials, [A] also admits bounded examples. Lean uses the full class in [A]. For each witnessing $0\lt p\lt 2$, the [moment](../SurfaceEnergies/Frozen/HasBracket.lean) at one is the integral of $\sigma(t)t^{p-1}$ over $(0,1)$. Theorem 3.1 chooses its constant for fixed $n,p$ before the potential or minimizer. A sequence in Remark 3.1 uses a common $p$.

4. **Theorem 3.1. Representatives and the gradient norm.** Nonnegativity holds almost everywhere. The same [continuous representative](../ASU/Frozen/Representative.lean) satisfies the estimate for every pair of points in $B_{1/4}$, with the [four-term modulus](../SurfaceEnergies/Frozen/HasModulus.lean) of (3.2) at positive distances and zero on the diagonal. The proof in the paper uses the norm on $B_1$. Lean proves the stronger bound with factor $C(n,p)(1+\|Du\|_{L^2(B_{3/4})})$, always finite by local membership. [Restriction](../SurfaceEnergies/Analysis/UnitBallModulus.lean) recovers the unit-ball form with the same constant whenever that norm is finite.

5. **Equations (3.3)–(3.10). Contained balls.** For (3.5), Lean takes $x_0\in B_{1/2}$ and $0\lt r\le R\le 1$ with $B_R(x_0)\subseteq B_1$, including tangency and equality. The [weight at one](../SurfaceEnergies/Analysis/WeightEndpoint.lean) extends (3.3) separately. A tangent ball can lack finite gradient energy. Lean uses the infimum over constant vectors of the squared $L^2$ distance to $Du$. This [extended oscillation](../SurfaceEnergies/Supporting/ExtendedOscillationSpec.lean) equals the integral about the mean for square-integrable gradients and is infinite otherwise. In (3.6)–(3.8) a bound on the gradient norm on $B_{1/2}(x_0)$ suffices. The [average estimates](../SurfaceEnergies/Supporting/BallAverageEstimates.lean) in (3.9)–(3.10) require only $H^1$ data on the larger ball.

6. **Remarks 3.1 and 3.2. Scope of the consequences.** Every nonnegative local minimizer on $B_1$ under [A] has a finite half-Hölder constant on $B_{1/4}$. The explicit estimate in Remark 3.1 applies whenever the unit-ball gradient norm is finite. The sequence statement retains the uniform global $H^1$ and moment bound. The continuous versions have compact closure in the compact-open topology on $B_1$. Remark 3.2 concerns the specific barrier $(R-|x|)^{\min(1/p,1)}$. Lean proves [zero trace for $0\lt p\lt 2$](../SurfaceEnergies/Frozen/ExponentRange.lean) and failure of $H^1$ membership for $p\ge 2$. The necessity claim concerns this barrier alone.

7. **Theorem 5.1. The interior free boundary.** The [half-ball statement](../SurfaceEnergies/Frozen/NoLinearGrowth.lean) uses the nonnegative setting of §5 and the [bounded smooth domain](../SurfaceEnergies/Frozen/SmoothDomain.lean) of §2. Nontriviality means that $u$ differs from zero on a set of positive measure. For one continuous version $f$ on $\Omega$, the [free boundary](../ASU/Frozen/FreeBoundary.lean) is $F=\partial\{x\in\Omega:f(x)\gt 0\}\cap\Omega$. At each $x_0\in F$, even a constant depending on $x_0$ fails on $B_{1/2}(x_0)\cap\Omega$. Lean also proves that $f(x)/\mathrm{dist}(x,F)$ is unbounded along positive points in every neighborhood of $x_0$. The theorem makes no existence claim for $F$.

8. **Lemma 5.1. The cutoff.** The [alternative](../SurfaceEnergies/Frozen/SmallOrBoundedGradient.lean) uses a pointwise bound on a continuous representative and an essential bound on its weak gradient. When the first bound fails, the scaled equation holds weakly and as an almost-everywhere identity for the trace of the weak Hessian on $B_{1/4}$. The trace is $-r^2/(a^2v)$ for $av\lt 1$ and zero for $av\ge 1$. The [contact-set argument](../SurfaceEnergies/Analysis/ScaledContact.lean) proves the value at equality even on a set of positive measure. The [constant example](../SurfaceEnergies/Examples/FullContact.lean) has contact throughout the ball.

9. **Theorem 5.2. The scalar norm.** The paper allows dependence on $n$ and $\|u\|_{L^2(B_1)}$. Lean obtains the factor $C(n)(1+\|u\|_{L^2(B_{3/4})})$ for the modulus $r\log(e/r)$ on $B_{1/2}$, with value zero at $r=0$. This gives a finite estimate under local minimality and implies the unit-ball dependence whenever the latter norm is finite. The [scale estimate](../SurfaceEnergies/Supporting/EighthScaleEstimate.lean) bounds the essential suprema on $B_{5/8}$ and $B_{3/4}$ by dimensional multiples of one plus the scalar $L^2$ norms on $B_{3/4}$ and $B_{7/8}$, respectively.

## Proof methods

- **Section 2.** The [Poincaré estimate](../SurfaceEnergies/Analysis/PoincareBall.lean) with constant $2R$ supplies coercivity for the weak Dirichlet problem. Orthogonality gives [Lemma 2.1](../SurfaceEnergies/Analysis/ReplacementEnergy.lean). [Harmonic gradient decay](../SurfaceEnergies/Analysis/ReplacementDecay.lean) yields the exponent $n+2\beta$ for unnormalized integrals in Lemma 2.2.
- **Section 3.** For [tangent balls](../SurfaceEnergies/Analysis/TangentBalls.lean), comparison at radius $R/2$ and monotonicity of the oscillation and of $s^n\omega_\sigma(s)$ suffice. In the [pointwise estimate](../SurfaceEnergies/Analysis/MeanPoints.lean), a ball of radius $|x-y|/2$ about the midpoint lies in both endpoint balls of radius $|x-y|$. This treats all positive distances in $B_{1/4}$ without subdividing the segment. The [extension](../SurfaceEnergies/Analysis/ModulusExtension.lean) passes from Lebesgue points to the continuous representative.
- **Section 4.** [`power_modulus`](../SurfaceEnergies/Frozen/PowerModulus.lean) proves that $1+\gamma/2$ uniquely maximizes the displayed exponent on $\max(1,\gamma)\lt p\lt 2$. The [application](../SurfaceEnergies/Analysis/PowerMinimizer.lean) gives Hölder exponent $2/(2+\gamma)$ for the minimizer.
- **Section 5.** For (5.2), [`phase_and_contact_ray`](../SurfaceEnergies/Supporting/PhaseAndContactRay.lean) gives the weak equation, $C^2$ regularity and $\Delta f=-1/f$ on $0\lt f\lt 1$. For each nearby positive point the [annular comparison](../SurfaceEnergies/Analysis/AnnularComparison.lean) fixes a nearest boundary point and one amplitude along the ray. For the scaled equation, [two-sided variations](../SurfaceEnergies/Analysis/ScaledVariation.lean) bound the distributional Laplacian. [Weak second derivatives](../SurfaceEnergies/Analysis/WeakHessian.lean) and [vanishing on level sets](../SurfaceEnergies/Analysis/ScaledContactLevels.lean) justify the strict cutoff. [Distributional subharmonicity](../SurfaceEnergies/Supporting/SubharmonicExcess.lean) of $(u-1)_+$ gives the interior bounds for the iteration.

## Scope

The formalization covers all eight numbered results, including both remarks. It also covers the negative-power application and the [ordinary](../SurfaceEnergies/Supporting/LogMoment.lean) and [scaled](../SurfaceEnergies/Supporting/ScaledLogMoment.lean) logarithmic moment estimates. It does not separately formalize the geometric motivation, the refinements after Remark 3.2, the lower bound for the barrier cost or the exploratory arguments in §5. Figure 1 illustrates explicit formulas. No numerical experiment is needed.

## References

The results above concern the Sobral–Teixeira–Urbano manuscript. The [ASU library](../ASU) provides Sobolev and harmonic analysis from the formalization of *Borderline regularity for degenerate variational problems with nondifferentiable potentials*. The paper cites Leitão, de Queiroz and Teixeira for the replacement estimates and De Silva and Savin for sharpness of the negative-power exponent. Lean proves the replacement estimates here. It optimizes the exponent in the displayed bound without asserting sharpness over the entire class of minimizers.
