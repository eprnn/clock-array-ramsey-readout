# Supplementary derivations

Notation and measurement assumptions follow the [Comment](../clock-array-ramsey-readout.pdf). The nearest-clock and finite-array examples use ideal phase evolution. The finite-lifetime section adds an independent amplitude-damping model for each nuclear Ramsey readout.

## Partial traces and analyzer equivalence

The orthogonal particle path labels remove the off-diagonal branch operators when the particle is traced out. Each spectator contributes a unit trace in either diagonal block, regardless of its overlap with its state on the other branch. If the particle is kept, a spectator contributes its branch overlap to the off-diagonal block. Tracing retained local motion commutes with this spectator trace. The diagonal position measure $|f(x)|^2\,dx$ yields the same spectator independence for a static source that controls the site unitaries continuously in position.

In the symmetric phase convention the left spinor is $|u_{Lj}\rangle=2^{-1/2}(e^{-ia_j/2},e^{ia_j/2})^\mathsf{T}$ and the right spinor is its complex conjugate. The midpoint bright and dark amplitudes differ between branches by a factor $1$ and $-1$, respectively. A dark string $b$ of Hamming weight $k$ therefore has joint probability
$$
P(s,b)=\mathbf1_{\{s=(-1)^k\}}\,
      \prod_j d_j^{b_j}(1-d_j)^{1-b_j},
\qquad d_j=\sin^2(a_j/2)
$$
when the source analyzer is aligned. The array's unconditional law is a product of Bernoulli variables at this setting. Summing over the spectator outcomes with $\mathbb E[(-1)^{b_j}]=\cos a_j$ gives the weighted single-clock joint law.

For the equatorial projector $E_j=(I+y_j[X\cos\beta_j+Y\sin\beta_j])/2$, its cross element is $\langle u_{Rj}|E_j|u_{Lj}\rangle=(\cos a_j+y_j\cos\beta_j)/2$. It is real, as is the product cross element. The joint source expectation therefore uses only the identity and $X$ components of the source effect. Dephasing the source in $X$ preserves these components for every product of the stated analyzers at once. The resulting state is a convex sum of source $X$ eigenstates tensored with positive conditional array states. This source–array separability construction uses the pure symmetric phase branches. Additional measurement bases can test coherences outside this equivalence.

## Finite lattice bound

The rectangular example contains $N_xN_yN_z=10^{23}$ cubic cells centered on simple-cubic sites. The pitch is $p=n^{-1/3}$. The lateral width is $W=N_xp=N_yp$, and the depth is $H=N_zp$. One site in the center of the front face is on the source axis. Define the front cell boundary $z_0=D-p/2$, source shift $\delta=\Delta x$, and
$$
F(z,\rho)=\frac{z}{(z^2+\rho^2)^{3/2}}.
$$
The exact inverse-distance difference at a site is $\int_0^\delta F(z+u,\rho)\,du$. At site centers $z\ge D$, its ratio to $\delta F(z,\rho)$ is between $(1+\delta/D)^{-2}$ and $1+\delta/D$. The lower bound follows from $(z+u)^2+\rho^2\le(1+u/z)^2(z^2+\rho^2)$. The upper bound follows from dropping the positive shift in the denominator.

For $z\ge z_0$, $\left|\nabla\log F\right|\le4/z_0$. Each point of a cell lies within $\sqrt3p/2$ of its center, so replacing the center value of $F^2$ by the cell average incurs a multiplicative factor between $\exp(-4\sqrt3p/z_0)$ and $\exp(4\sqrt3p/z_0)$. The cross section of the cell prism contains a centered disk of radius $W/2-p$ and is contained in a centered disk of radius $\sqrt2(W/2+p)$. These bounds allow the offset of the chosen axial site from the exact center of the face.

Over a cylinder, the transverse integral of $F^2$ is
$$
\int_0^R 2\pi\rho F(z,\rho)^2\,d\rho
=\frac\pi2\left(\frac1{z^2}-\frac{z^2}{(z^2+R^2)^2}\right).
$$
An axial primitive of the parenthetical term is
$$
-\frac1z-\frac{\arctan(z/R)}{2R}+\frac{z}{2(z^2+R^2)}.
$$
Evaluating this between $z_0$ and $z_0+H$, multiplying by the density and by $[tGM\omega_c\delta/(2c^2)]^2$, and applying the shift and cell bounds encloses $\sum_j a_j^2$. For $|a_j|\le a_{\max}<\pi/2$, integration of $u\le\tan u\le u\sec^2 a_{\max}$ on $[0,|a_j|]$ gives
$$
a_j^2/2 \le -\log\cos a_j \le a_j^2/(2\cos^2 a_{\max}).
$$
Exponentiating the two bounds on the overlap exponent gives $0.6963836754\ldots\le V\le0.6993562730\ldots$ before conservative rounding. This rectangular array and the continuum cube use the same density, clock count and axial source distances, with different cross sections.

## Counting at one lifetime

Let $\mu=\sum_jd_j$ be the predicted mean dark count in the lossless cube at a $0.46$ s hold. A single preparation has probability at most $\mu$ of giving any dark outcome. For $R$ independent preparations the chance of seeing at least one is at most $1-(1-\mu)^R$. Thus reaching 95% requires $R\ge\log(0.05)/\log(1-\mu)$. The verifier uses `log1p` to retain the contribution of tiny $\mu$.

For an initially bright qubit, amplitude damping with population lifetime $T_1$ multiplies its Ramsey coherence by $e^{-t/(2T_1)}$. With zero differential gravitational phase the midpoint-dark probability becomes $[1-e^{-t/(2T_1)}]/2$, about 0.197 at one lifetime. The spectroscopy reference concerns the measured $^{45}$Sc solids and their ensemble response. A source-fringe prediction in a dissipative setting would require the overlap of the source-conditioned crystal and decay environments. [Liu et al., arXiv:2508.17538v3](https://arxiv.org/html/2508.17538v3)
