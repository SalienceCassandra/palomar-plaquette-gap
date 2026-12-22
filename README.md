# Sharp spectral gaps on a finite gauge plaquette

**Cassandra Gustafson · Lean 4.37.1 · Mathematical physics and spectral theory**

Suppose we can impose a fixed total potential on a small gauge system. Which way of distributing it makes the first two energies as close as possible? And if we change the system at each scale, when will every limiting measurement still decay at a given rate?

For a square with four links and a finite gauge group, the **unique worst distribution is flat outside the required zeros**. We compute its exact gap, prove that it is attained, and use it to test limiting measurements. This calculation needs uniform averaging on each link and two or more prescribed zero conjugacy classes including the identity. The group may be noncommutative.

The two scale families in §5 illustrate why a positive answer on every finite system leaves an important question open. The physical gap stays exactly 1 in one family and tends to zero in the other.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Earlier audit](Antecedents.lean) · [Comparison targets](comparator.json) · [Provenance](formalization.yaml)

## 1. One square and its physical states

Give the four consecutive oriented edges of a square labels $g,h,k,l$ in a finite group $G$ with $N$ elements. Changing the local frames at the four vertices by $a,b,c,d$ changes these labels to

$$
(agb^{-1},\ bhc^{-1},\ ckd^{-1},\ dla^{-1}).
$$

A real state is gauge invariant when its value is unchanged by every such transformation. The ordered product $x=ghkl$ changes by conjugation. Three of the four edges can be set to the identity by a change of frames. Consequently invariant states are exactly the functions $f(ghkl)$ for which $f$ is constant on conjugacy classes. Pullback preserves the inner product defined by uniform means.

Each link contributes its rate times the difference between the state and its uniform average over that link. The remaining term multiplies the state by $V(ghkl)$. Holding three edges fixed, the product is a bijective function of the remaining edge. Thus all four averages reduce to the same group mean. Writing $\kappa$ for the sum of the four link rates gives

$$
H_V f(x)=\kappa(f(x)-\bar f)+V(x)f(x),\qquad
\bar f=N^{-1}\sum_{x\in G}f(x).
$$

**`invariant_eigen_iff`** proves that a real number is an eigenvalue with a nonzero invariant state exactly when this reduced equation has a nonzero class-function eigenstate. This algebraic equivalence allows arbitrary real rates and potential. A class potential makes the invariant sector stable. For the spectral estimates we take $\kappa>0$ and nonnegative class potentials. The usual refresh interpretation takes each rate nonnegative.

## 2. Why the first two levels are really there

Assume $V(1)=0$ and $V(z)=0$ for some $z\ne1$. Write $Z_V$ for the zero set. Below energy $\kappa$, the eigenvalue equation forces every nonzero eigenstate to have nonzero mean. Normalizing that mean to 1 and writing the energy as $\kappa-s$ gives

$$
\psi(x)=\frac{\kappa}{s+V(x)},\qquad
\sum_x\frac{\kappa}{s+V(x)}=N.
$$

The sum decreases strictly for $s>0$. At $\kappa/N$ the identity term alone is $N$, while at $\kappa$ the sum is at most $N$. Continuity gives a unique root in this interval. Thus there is just one eigenlevel below $\kappa$, with a one-dimensional eigenspace and a strictly positive mean-one state.

To attain the edge itself, take $|Z_V|$ times the indicator of the identity minus the indicator of $Z_V$. This class function is nonzero, has mean zero and is supported on the zeros. Its energy is $\kappa$. These facts certify **the gap between the lowest and next distinct eigenvalues**. They are packaged in `Plaquette.Gap` and proved in `gap_exists`. Requiring a second zero is what makes this particular edge witness work.

## 3. A sharp bound under a budget

Let $W$ be zero on a fixed union $Z$ of conjugacy classes containing the identity and another element. Elsewhere let it equal $M>0$. Allow any nonnegative class potential $V$ with $V=0$ on $Z$ and $\sum_x V(x)\le\sum_x W(x)$. Additional zeros are allowed. The sums count **group elements**, so larger classes contribute proportionally more.

For gaps $s$ of $V$ and $b$ of $W$, **`gap_identity`** gives the following exact comparison. It holds for any pair of nonnegative potentials satisfying the two gap certificates at the same positive rate.

$$
(s-b)\sum_x\frac{1}{(b+V(x))(s+V(x))}
=\sum_x\frac{W(x)-V(x)}{(b+W(x))^2}
+\sum_x\frac{(V(x)-W(x))^2}{(b+V(x))(b+W(x))^2}.
$$

This follows by subtracting the two scalar root equations and expanding reciprocals. For our reference $W$ the first sum on the right is the unused budget divided by $(b+M)^2$. The second is strictly positive unless $V=W$. The factor on the left multiplying $s-b$ is positive. Hence **`plateau_minimum`** proves existence, $\kappa/N\le b\le\kappa$, and $s\ge b$ with equality exactly for $V=W$.

Writing $m=|Z|$, **`gap_polynomial`** reduces the reference root to

$$
N\bigl(b^2+(M-\kappa)b\bigr)=\kappa M m.
$$

At $M=\kappa$ the positive solution is $b=\kappa\sqrt{m/N}$. If $Z=G$, the only allowed potential is zero and the gap is $\kappa$. All formulas include that case.

### A square with eight symmetries

Use the eight rotations and reflections of a square as the group. Each link has rate 1. Prescribe zeros at the identity and the half-turn. The three remaining conjugacy classes each have two elements.

| Potential per element | Quarter turns | Axis reflections | Diagonal reflections | Sum | Gap |
|---|---:|---:|---:|---:|---:|
| Flat | 4 | 4 | 4 | 24 | 2 |
| Uneven | 2 | 4 | 6 | 24 | ≈ 2.123 |

The first row gives ground energy 2 and next energy 4. In the second row the scalar equation is $1/s+1/(s+2)+1/(s+4)+1/(s+6)=1$. At $s=2$ the left side is $25/24$, so its root is strictly larger. This table illustrates the general theorem. The decimal and this particular group calculation are explanatory arithmetic outside the selected Lean statements.

## 4. From a finite spectrum to measurements at many scales

At index $n$, let the physical spacing be $a_n>0$. A sample has finitely many energies $e_{ni}\ge0$ and nonnegative weights $w_{ni}$. Write

$$
C_n(t)=\sum_i w_{ni}\exp(-t e_{ni}/a_n).
$$

Time is integer valued. Assume convergence to a finite $C(t)$ at each integer $t\ge1$. The number of terms may change and the total weight at time zero may be unbounded. Zero weights and empty samples are allowed.

**`decay_iff_escape`** says that $C(t+1)\le C(1)\exp(-\delta t)$ for all integers $t\ge0$ exactly when, for each real $r<\delta$, the total weight at rates $e_{ni}/a_n\le r$ tends to zero. Splitting the sum at $r$ proves sufficiency by passing to the limit and then taking $r$ up to $\delta$. For necessity each low-rate term contributes at least its weight times $\exp(-r t)$. Comparing at large fixed times forces that weight to disappear. This test permits individual slow modes whose weights vanish.

### A uniform test that uses the Hamiltonian

Allow the finite groups, reference potentials, positive rates, heights and spacings to vary with $n$. Keep the hypotheses of §3 at each index. A compatible sample uses one allowed potential at that index. Every energy in it is a strictly positive excitation above the *same actual lowest level*, and the excited level must also be an eigenvalue. Any nonnegative weights can be used. In particular a unit-weight measurement of the lowest excitation is permitted.

For $\delta>0$, **`uniform_probe_criterion`** proves equivalence of the following two assertions.

1. For each $0<r<\delta$, all sufficiently large indices satisfy

   $$
   N_n\left((a_n r)^2+(M_n-\kappa_n)a_n r\right)\le\kappa_n M_n m_n.
   $$

2. Along **every** path of indices tending to infinity, **every** compatible sample sequence with a pointwise limit at positive integer times satisfies the decay bound above at rate $\delta$.

The first assertion says that the lower limit of $b_n/a_n$ is at least $\delta$. No eventual inequality at the endpoint is required. To see why the reverse implication is informative, suppose the test fails. Along an infinite subsequence the reference gap in physical units is below some $r<\delta$. A further subsequence converges to a number in $[0,r]$. Measuring just that attained first excitation with weight 1 gives a convergent probe violating the proposed bound. Detection of this level is built into the quantifier over probes. A restricted laboratory observable could miss it.

## 5. Two exact changes of scale

Let $j=n+1$ and fix any nontrivial finite group $K$. Use $K$ times a cyclic group of order $j^{2p}$ and set $\kappa=M=1$. The potential vanishes precisely when the cyclic component is the identity. The fraction of zeros is $j^{-2p}$ and the gap in lattice units is $j^{-p}$. The proof of `even_gap` derives this from the polynomial.

| Size of cyclic factor | Lattice gap | Spacing | Physical gap |
|---|---:|---:|---:|
| $j^2$ | $1/j$ | $1/j$ | $1$ |
| $j^4$ | $1/j^2$ | $1/j$ | $1/j$ |

**`scaled_gaps`** proves both exact physical gaps. **`collapse`** proves convergence of the second one to zero. Both models have a positive gap at every finite index. These families change the internal group while retaining a single square. They do not approximate a specified continuous gauge group by construction.

## 6. When can one choose observation times in advance?

These three results concern general finite samples as in §4. They require no gauge realization.

- **`common_schedule`** starts with countably many probes, each converging at positive integer times and satisfying the limiting bound with the same real rate. For any integer cap tending to infinity and any strictly positive tolerances depending on the probe and time, there exists a nondecreasing integer schedule $T_n$ tending to infinity below the cap. Eventually, simultaneously for $p\le T_n$, the reading at $T_n+1$ multiplied by $\exp(\delta T_n)$ is at most $C_p(1)$ plus the specified tolerance at $(p,T_n)$. At each fixed time one waits until the finitely many required estimates hold on the entire tail.
- **`decay_iff_common_schedule`** gives the converse as well. Under the same convergence assumption the limiting bounds are equivalent to existence of one diverging schedule on which each probe's rescaled readings are eventually bounded by a finite constant of its own. Such a bound forces vanishing low-energy weight. The proof supplies no algorithmic rate of convergence.
- **`prescribed_schedule_obstruction`** shows why the order of choices matters. Given any diverging schedule in advance and $\delta>0$, take spacing $1/(n+1)$, rates $\delta$ and $\delta/2$, and weights 1 and $\exp(-\delta T_n/4)$. Every fixed-time reading tends to $\exp(-\delta t)$, yet the rescaled readings at $T_n+1$ diverge. The second term alone then equals $\exp(\delta T_n/4-\delta/2)$.

## 7. Relationship to the earlier Yang–Mills argument

The June 2024 draft *A Rigorous Proof of the Mass Gap in Yang-Mills Theory via Numerical Diagonalization* proposed a gap of at least $C/a$ using a trial state and Gershgorin enclosures (§§3.3 and 8.3, equations 9 and 18). The recovered reasoning does not establish an isolated second level with the required uniform constants. A trial energy bounds the lowest level from above. A common enclosure for both levels is consistent with an arbitrarily small separation. Independence from the lattice volume alone leaves possible dependence on the spacing.

[Antecedents.lean](Antecedents.lean) collects 47 earlier theorems and lemmas, including the ten initial audit statements. It ports the three *Elastic Mathematics 07* modules, updates imports, visibility and tactics, and renames the older transfer namespace to `YangMillsAudit.EarlierTransfer`. It includes weighted row tests for given eigenpairs, small examples, conversion of units and a conditional transfer argument. Under a fixed positive lower bound in lattice units, vanishing spacing and bounded total spectral weight, every positive-time reading goes to zero. A zero signal by itself cannot identify a nontrivial limiting theory.

The present development replaces an assumed separation with a calculation for one explicit finite Hamiltonian. It also replaces a sufficient bound on every excitation and the total weight with a necessary and sufficient condition for limiting probe decay, assuming convergence at positive integer times. The comparison selects the eleven results in §§1–6. Their proofs are independent of the historical audit.

### Relation to the literature and limits

- [A. Mariani, S. Pradhan and E. Ercolessi](https://arxiv.org/abs/2301.12224) develop finite-group lattice gauge Hamiltonians and their invariant spaces. Compare their equation (2.13). Here the electric operator on a link is the normalized complete-graph Laplacian times its rate. We allow a class potential subject to the stated zeros and budget. The exact optimization depends on this choice.
- [M. Keller, D. Lenz, H. Vogt and R. Wojciechowski](https://arxiv.org/abs/1101.0373), Theorem 1.1, give spectral background for long-time decay with a fixed operator and vector. Here the finite samples themselves vary. Uniform control over all cutoff paths, the order of limit and observation time, and the exact optimizing potential are the focus.
- [A. Jaffe and E. Witten](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf), §4, formulate the four-dimensional existence and mass-gap problem. The present finite system has no interacting lattice of many squares, no construction on four-dimensional space, and no reconstruction of a nontrivial quantum field theory. Passing from probe decay to a continuum spectral claim would also require a sufficiently detecting class of probes. These questions remain open here.

The comparison identity is an elementary reciprocal expansion for a diagonal operator with a rank-one perturbation. The specific result developed here combines sharp optimization, an attained excitation, and a necessary and sufficient test on changing families. No priority claim or exhaustive novelty assessment is made.

## 8. Verification and authorship

With the pinned Lean toolchain and Mathlib available, run the following from the repository root.

```sh
lake exe cache get
lake build
```

`Challenge.lean` contains the definitions and eleven intentional statement placeholders used by Comparator. `Solution.lean` proves all eleven in a separate module without importing Challenge. `Antecedents.lean` builds separately. The two proof modules have no unfinished proofs. For a lean build of the proofs alone use `lake build Solution Antecedents`.

The development check compiled the modules, inspected axiom dependencies, compared the fully printed shared definitions and used Comparator on separate Lean exports. Lean's default kernel, con-ron and NanoDa accepted the selected proof export locally. The local comparison ran without sandbox isolation. The Palomar service independently builds, compares, renders and reviews an exact public commit. Local checks cannot predict its editorial decision.

Cassandra Gustafson directed the questions through natural language and maintains this project. AI systems developed the mathematical arguments, formal statements, Lean code, checks and exposition. The earlier manuscript is cited for the research question. Its title records its historical claim. No independent human peer review has been conducted.

The proposed project license is [Apache 2.0](LICENSE). Reproducible inputs include the pinned [toolchain](lean-toolchain), [Lake project](lakefile.toml) and [dependency manifest](lake-manifest.json).
