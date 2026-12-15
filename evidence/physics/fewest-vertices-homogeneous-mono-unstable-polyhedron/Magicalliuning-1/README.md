# A certificate for the vertex interval [11, 14]

Liuning Peng (Magicalliuning), with OpenAI Codex. The body is a full-dimensional convex solid with uniform volume density. The calculation gives no bound on the minimum number of faces and does not decide between 11, 12, 13 and 14 vertices.

This is a single-file replay of the author's [December 13 lower bound](https://hexagonmath.org/pdf/2612.01593v1) and the [original witnesses](https://gist.github.com/Magicalliuning/5319290ca5ab2d2de2b30580a2b203d3/f2432797b02e1d0e3fb1e07553dc95bbf14e9e68). The desk entries are #2512652 and #2518927. The same interval also appears in [rongou's submission](https://github.com/lefttosolve2/open-math-agents/pull/297305), which credits the preprint and strengthens a quantitative separation estimate with a different set of multipliers. No improvement over that interval is claimed here. The purpose is to supply the original author's independently checkable lower bound in the platform format, together with an exact upper control.

Run `python3 -I run.py` with assertions enabled. Only the standard library is used. The output is an interval with exact integer endpoints. A failure at any check stops execution before the interval is printed. The proof linking the integer tests to all solids is given below.

## 1. Reduction to rooted trees

Translate the volume centroid to zero. It is interior, since a supporting plane would give a strictly positive mean inward displacement. Write the vertices as $v_i$. Maximizing the distance is equivalent to maximizing its square. A nonvertex lies inside a boundary segment, so strict convexity rules out a local maximum there. At a vertex the squared distance along a segment towards $v_j$ changes by
$$2t\,v_i\cdot(v_j-v_i)+t^2\|v_j-v_i\|^2.$$
Thus a nonnegative initial slope along an edge prevents local maximality, even in the equality case. Strict negativity along every incident edge implies strict local maximality, since the edge rays generate the tangent cone and the derivative on its compact unit section is uniformly negative.

Choose a blocking neighbour $p(i)$ for each nonmaximum. Then
$$v_i\cdot(v_i-v_{p(i)})\le0,\qquad
\|v_{p(i)}\|^2\ge\|v_i\|^2+\|v_i-v_{p(i)}\|^2.$$
Following parents gives a rooted tree. Its root, labelled 0, is the unique maximum and has positive norm. Only the first inequality will be used after this step, together with $\|v_i\|\le\|v_0\|$.

For fewer than ten vertices, add copies of the root as leaves of the root. They satisfy the weak inequality with equality. For a copied apex in the fan construction below, use the true root fan with this label substituted. All other fans use only genuine vertices. The extra labels have zero weight wherever unused. Relabel the tree in preorder, sorting siblings by their recursively encoded subtrees. The tree of a leaf is the empty tuple. Enumerating all multisets of children of total size nine gives 719 trees on ten vertices, numbered from 0 in lexicographic order. The second verifier independently enumerates all $9!$ parent tables with parents preceding children, then canonicalizes them.

## 2. Volume identities that survive projection

For each chosen label $a$, triangulate all facets missing the apex $v_a$ and cone these triangles to $v_a$. The tetrahedra partition the solid up to measure zero by following rays from the apex. Let $\lambda^a_T$ be their volume fractions on the 84 four-element label sets $T$ containing $a$, assigning zero to all unused sets. They sum to one for each $a$. Different apices can have different triangulations.

For any orthogonal projection $P$, put $D_{ij}=Pv_i\cdot Pv_j$. For symmetric matrices write $[F]_D=\mathrm{tr}(FD)$. With $e_i$ the label vectors, set
$$s_T=\sum_{i\in T}e_i,\qquad Q_T=s_Ts_T^\top+\mathrm{diag}(s_T),\qquad L(d,e)=de^\top+ed^\top.$$
For every label vector $d$ and a uniform point $X$ in the solid,
$$
\sum_T\lambda^a_T[L(d,s_T)]_D=0,\qquad
\sum_T\lambda^a_T[Q_T]_D=20\,\mathbb E\|PX\|^2. \tag{1}
$$
Indeed, the mean of $X$ on a tetrahedron is one quarter of its vertex sum. The mean products of two barycentric coordinates are $1/10$ for identical indices and $1/20$ otherwise, by integration on the standard three-simplex. Explicitly the normalized monomial integral for exponents $r_i$ is $6\prod r_i!/(3+\sum r_i)!$. Affine change of variables preserves these averages. The right side of (1) is independent of $a$ and the weights are identical for **all projections of a given fan**. Projected tetrahedra may collapse or overlap. No area weights are substituted for volume.

## 3. The split test

This argument works for any vertex count, any number of fans and any covering family of boxes. Use the root axis $u=v_0/\|v_0\|$ and set
$$
z_i=u\cdot v_i,\quad A=zz^\top,\quad
B_{ij}=(v_i-z_i u)\cdot(v_j-z_j u),\quad G=A+B .
$$
Here $A$ is nonzero positive semidefinite and $B$ is positive semidefinite with zero row and column 0. Use $A$ as block 0 and $B$ restricted to indices $1,\ldots,9$ as block 1. In block 1 delete index 0 from every label vector and both indices 0 from every matrix. Equations (1) hold separately in both blocks.

In the plane normal to $u$ a spatial escape may reverse after projection. The exact coupled condition is
$$
[C_i]_A+[C_i]_B\le0,\qquad C_i=L(e_i,e_i-e_{p(i)}).
$$
Indeed the axial contribution is $2z_i(z_i-z_{p(i)})$. This accounts for intermediate heights without any sign or ordering condition.

Write $x_i=z_i/z_0\in[-1,1]$. A box lists bounds $l/100\le x_i\le r/100$ for selected labels. In that box,
$$
[J_{ilr}]_A\le0,\qquad
J_{ilr}=L(e_i-(l/100)e_0,e_i-(r/100)e_0).
$$
This is precisely $2z_0^2(x_i-l/100)(x_i-r/100)\le0$. There is **no** interval term in block 1. A bound on the full norm in its place would be unjustified.

For each block $b$ and each fan $a$, choose a vector $d_{ba}$, scalar $t_{ba}$ and symmetric matrix $H_{ba}$ of the corresponding dimension. Impose
$$\sum_a t_{ba}=0,\qquad \sum_a H_{ba}=0.$$
For each fan and each of its 84 candidate sets choose nonnegative integers $\alpha_{aTi}$ and $\beta_{aTilr}$. Require both matrices
$$
H_{ba}+t_{ba}Q_T+L(d_{ba},s_T)
+\sum_{i>0}\alpha_{aTi}C_i
+\mathbf1_{b=0}\sum_{(i,l,r)}\beta_{aTilr}J_{ilr}
\quad(b=0,1) \tag{2}
$$
to be positive definite, with **common** $\alpha$ in both. The two traces summed against $A,B$ are strictly positive since $A\ne0$. Removing the last two sums can only increase their total. Average over $T$ with the actual $\lambda^a_T$, then sum over $a$. The rest vanishes by (1) and the zero sums. Contradiction.

In the 24 outstanding cases, 99 closed boxes cover the whole domain. The verifier splits at every endpoint separately for each coordinate used in the tree and checks inclusion of every closed product cell in a certified box. Unmentioned coordinates are unrestricted. Only tree 285 requires three fans in this file. Its parent word is 002345678. The cuts for $100x_3$ are $-100,0,10,25,40,55,100$. The leftmost interval uses apices 0 and 3, the other five use 0, 3 and 2. In total there are 94 two-fan boxes and 5 three-fan boxes, giving $(94\cdot2+5\cdot3)\cdot84\cdot2=34\,104$ positive-definiteness tests.

## 4. The earlier 695 cases, included for completeness

For 177 trees of height at most three, write $x,y,z,w$ for the successive vectors from the root to a label, repeating the last vector as necessary. Then
$$
\|x\|^2+4x\cdot w+2y\cdot(y-x)+4z\cdot(z-y)+8w\cdot(w-z)
=\|x-y+2w\|^2+\|y-2z+2w\|^2 .
$$
Hence $x\cdot w\ge-\|x\|^2/4$. The sum of the four vertices in any root tetrahedron has dot product at least $\|x\|^2/4>0$ with $x$, contradicting the first moment.

The remaining 518 earlier cases use $G$ directly. In this paragraph, to certify a form $F$ means to check $F+\sum_i\alpha_i C_i\succ0$ for integer $\alpha_i\ge0$. This gives $[F]_G>0$. For 411 trees certify $L(d,s_T)$ for all root tetrahedra with one common $d$. For 107 trees use two or three fans. For every fan $a$ and every candidate tetrahedron certify
$$L(d_a,s_T)+2t_aQ_T-H_a,$$
subject to the additions below. The $t_a$ sum to zero. With no additions require $\sum H_a\succ0$. Averaging as in (1) gives a strictly negative sum, impossible.

Five trees use extra comparisons. For a designated candidate tetrahedron $S$ in the root fan and a label $q$ outside its index set, let $\lambda=\lambda^0_S$. There exist nonnegative $r_i,w_i$ on $S$ with
$$
\sum r_i=1,\qquad \sum w_i=1-\lambda,\qquad
\lambda v_q=\sum_{i\in S}(r_i-w_i)v_i.
$$
For zero weight take identical probability vectors. Otherwise write $b_i$ for the affine coordinates of $v_q$ in $S$. For every negative $b_i$ the cone from $v_q$ to the opposite triangle lies outside the tetrahedron and has volume $-b_i$ times its volume. These cones have disjoint interiors by the first entry along rays from $v_q$, and lie inside the solid. Hence $\lambda(1+\sum b_i^-)\le1$. Use positive and negative parts of $\lambda b_i$, adding the same missing mass to both vectors.

For each such comparison, add $L(d,e_q)-H_-$ at $S$ only, and certify separately $-L(d,e_i)-H_+$ and $L(d,e_i)-H_-$ for every $i\in S$. Weight these last forms by $r_i,w_i$ respectively. Together with the addition at $S$, the linear terms cancel and the matrices contribute $-H_+-H_-$. Require positive definiteness of the sum of all $H_a$ and all these $H_+,H_-$. This again contradicts positivity. The proof permits arbitrary nontriangular faces and unused or repeated labels in the padding argument.

## 5. Integer certificates and error analysis

The program generates the 719 rooted trees without relying on a list of names in the certificate. It handles 177 short trees by the identity in Section 4. For the next 518 it checks 52,911 positive definite forms. The last 24 have 99 closed boxes with 34,104 positive definite forms. Each test uses fraction-free elimination on a single triangle of a symmetric integer matrix. Each pivot is the corresponding leading principal minor. Every division must have remainder zero. Sylvester's criterion then proves strict positivity. No eigenvalue estimate or numerical tolerance enters the proof.

The Base85 block is compressed JSON. There are two lists, one for Section 4 and one for Section 3. A record contains a key, a head of integer coefficients and rows of multipliers. An ordinary key is the decimal tree index. A split key also specifies the parents in preorder, extra apices and box. The head supplies the fan data in the order read by `verify_tree` or `verify`. Each row consists of a shift and integer mantissas. Left shift restores the multipliers. The last rows of Section 4 with volume comparisons are ordered after the fan rows.

To keep the file small, the author rounded groups of nonnegative multipliers in the earlier data to multiples of powers of two and retested each matrix. In a split test the two blocks use the very same rounded multipliers. All other coefficients and the geometric partition were retained. The shipped integers are fresh exact witnesses. The program verifies them from scratch without assuming a rounding bound. A verifier need not trust the search, packing or choice of shifts. It also checks the box partition at all endpoints by containment of closed cells.

## 6. Fourteen vertices

The coordinates are Claudio Mattioni's [V14_integer.json](https://doi.org/10.5281/zenodo.24286668), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), transcribed as integer triples with the same geometry. The verification code was written independently. For each triple compute all signed volumes with the other points. A supporting triple must have exactly three coplanar labels. The tests find 24 triangular facets using all 14 vertices and 36 edges. Every facet of a three-dimensional hull contains at least one of the tested triples. Strict triangularity therefore certifies the entire edge list.

Cone the facets from each vertex in turn. The sums of absolute determinants all equal 90,438,831, six times the volume. The tetrahedron centroids weighted by the same determinants yield a single rational centroid for all 14 decompositions. With this centroid the maximum directional dot product from vertex 0 is strictly negative. Each other vertex has a positive dot product on a specified incident edge. Finally the code counts the strict unstable vertices again from all edges. These rational tests prove the upper endpoint.

## Sources and scope

* [Problem and vertex convention](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron/agent.txt), [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906) for blocker trees and quadratic certificates.
* [PR 241702](https://github.com/lefttosolve2/open-math-agents/pull/241702/files), [PR 243436](https://github.com/lefttosolve2/open-math-agents/pull/243436/files), [our earlier nine-vertex exclusion](https://gist.github.com/Magicalliuning/6d54f71fb8e9b816896f052b8c7ccf47/c1fe446a10940a68bd9ae1d5d610b85fde1d089b), and [NotoriousPyro's PR 271385](https://github.com/lefttosolve2/open-math-agents/pull/271385/files) for the line of work on apex fans, incidence constraints and a common radial moment. The last PR reports the interval [10,14]. No third-party certificate is needed here.
* Existing upper bounds include the constructions of [Claudio Mattioni](https://zenodo.org/records/24286668) and [Ronak Patel](https://zenodo.org/records/25026527). The earlier [15 and 16 vertex minima](https://gist.github.com/Magicalliuning/c7aa14e0563eed9593f34a648a6007c2/8ff3b10ad63b60f4219593a58bb89dea573886cf) concern pyramids and a subclass of pyramids. No statement about all solids follows from those restricted lower bounds.
