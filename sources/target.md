# Effective Thresholds, Source-and-Sink-Free Extremal Theory, $n = kr + 1$ Classification, and $n = 3k$ Non-Uniqueness for $k$-Geodetic Digraphs

## 1. Primary-Source Quotations (Verbatim)

In *Turán problems for $k$-geodetic digraphs* (James Tuite, Grahame Erskine, and Nika Salia, [arXiv:2102.04957v2](https://arxiv.org/pdf/2102.04957v2#page=6), 28 March 2022; *Graphs and Combinatorics* **39**:25, 2023), Section 2 (pp. 5–6) studies the maximum size $\operatorname{ex}(n;k)$ of a strongly connected $k$-geodetic digraph of order $n$ (Definition 6), defines the construction $G(n,k)$ (Definition 9), tabulates small values for $k \in \{3, 4, 5, 6\}$ in Table 1 (whose $n = 3k$ entries are $(k, n) \in \{(3, 9), (4, 12), (5, 15), (6, 18)\}$), and states verbatim:

> Table 1 displays the results of computational work on the values of $\operatorname{ex}(n;k)$ for some small values of $n$ and $k \geq 3$. It can be seen that the digraph $G(n,k)$ has largest possible size whenever $n = kr + s$, where $s \leq \min\{r, k-1\}$. In fact for $n$ and $k$ in the above range such that $k|n$ we can say further that the underlying undirected graph of $G(n,k)$ is the unique graph with size $\frac{n^2}{k^2} + \frac{(k-2)n}{k}$ that has a strongly-connected $k$-geodetic orientation. This leads us to make the following conjecture that generalises Theorem 7.
>
> **Conjecture 10.** For $k \geq 2$ and sufficiently large $n$,
> \[
> \operatorname{ex}(n;k) = \left\lfloor \frac{n}{k} \right\rfloor^2 - (k+2)\left\lfloor \frac{n}{k} \right\rfloor + 2n.
> \]
> Also if $k|n$, then $G(n,k)$ is the unique extremal digraph with that order.

In Section 3 (Theorem 15, p. 10), the authors classify the extremal $2$-geodetic digraphs without sources or sinks of odd order $n = 2r + 1 \geq 11$, finding $2r + 1$ pairwise non-isomorphic digraphs.

## 2. Restated Definitions and Explicit Digraph Families

All definitions below are restated in self-contained notation (separate from the verbatim quotations in Section 1). All digraphs $G = (V(G), E(G))$ are finite, with order $n = |V(G)|$ and size $m = |E(G)|$, where $E(G) \subseteq V(G) \times V(G)$ consists of ordered pairs (written $u \to v$). Throughout, isomorphism ($G \cong H$) means directed digraph isomorphism: a bijection $\varphi : V(G) \to V(H)$ such that $u \to v \in E(G)$ if and only if $\varphi(u) \to \varphi(v) \in E(H)$.

1. **Walks and $k$-geodecity.** A *directed walk* of length $\ell \geq 0$ from $u$ to $v$ is a sequence $(v_0, v_1, \dots, v_\ell)$ of vertices with $v_0 = u$, $v_\ell = v$, and $v_i \to v_{i+1} \in E(G)$ for $0 \leq i < \ell$; for $\ell = 0$ there is the trivial walk $(u)$ from $u$ to $u$. For an integer $k \geq 2$, a digraph $G$ is **$k$-geodetic** if for every ordered pair $(u, v) \in V(G) \times V(G)$ (including $u = v$), there is at most one directed walk of length at most $k$ from $u$ to $v$ in $G$. In particular, a $k$-geodetic digraph has no loops, no parallel arcs, and no closed directed walks of lengths $1, \dots, k$.
2. **Semidegrees, strong connectivity, converses, and underlying graphs.** For $u \in V(G)$, let $N^+(u) = \{v : u \to v\}$, $N^-(u) = \{v : v \to u\}$, $d^+(u) = |N^+(u)|$, $d^-(u) = |N^-(u)|$, $\delta^+(G) = \min_u d^+(u)$, and $\delta^-(G) = \min_u d^-(u)$. A vertex $u$ is a *source* if $d^-(u) = 0$ and a *sink* if $d^+(u) = 0$; thus $G$ has no sources and no sinks if and only if $\delta^+(G) \geq 1$ and $\delta^-(G) \geq 1$. A digraph is *strongly connected* if every vertex reaches every other by a directed walk. The *converse* $G^{\mathrm{rev}}$ of $G$ is obtained by reversing every arc; $G$ is *self-converse* if $G \cong G^{\mathrm{rev}}$. The *underlying undirected graph* $\overline{G}$ has vertex set $V(G)$ and an undirected edge $\{u, v\}$ whenever $u \to v \in E(G)$ or $v \to u \in E(G)$.
3. **Extremal functions.** For integers $k \geq 2$ and $n \geq k + 1$, define:
   - $\operatorname{ex}(n;k)$: the maximum size $|E(G)|$ of a strongly connected $k$-geodetic digraph of order $n$;
   - $\operatorname{ex}_{\geq 1}(n;k)$: the maximum size $|E(G)|$ of a $k$-geodetic digraph of order $n$ with $\delta^+(G) \geq 1$ and $\delta^-(G) \geq 1$ (no sources and no sinks).

   Writing $n = kr + s$ with $r = \lfloor n/k \rfloor$ and $0 \leq s < k$, set
   \[
   f(n, k) := \left\lfloor \frac{n}{k} \right\rfloor^2 - (k+2)\left\lfloor \frac{n}{k} \right\rfloor + 2n = r^2 + (k-2)r + 2s.
   \]
4. **The digraph $G(kr, k)$.** For integers $k \geq 2$ and $r \geq 2$, $G(kr, k)$ has vertex set $\{u_{i,j} : 1 \leq i \leq r,\; 0 \leq j \leq k-1\}$ and arcs
   \[
   u_{i,j} \to u_{i,j+1} \quad (1 \leq i \leq r,\; 0 \leq j \leq k-2), \qquad u_{i,k-1} \to u_{i',0} \quad (1 \leq i, i' \leq r,\; i \neq i').
   \]
   (This is isomorphic to Definition 9 of Tuite, Erskine, and Salia for $k \mid n$, which indexes the second coordinate by $1 \leq j \leq k$, via $j \mapsto j + 1$.)
5. **The extremal families for $n = kr + 1$.** Fix integers $k \geq 2$ and $r \geq 3$.
   - **$B_{k;r,t}$ ($0 \leq t \leq r-1$) and $B'_{k;r,t}$:** Vertex set $\{u_{1,j} : 0 \leq j \leq k\} \cup \{u_{i,j} : 2 \leq i \leq r,\; 0 \leq j \leq k-1\}$. Arcs:
     - $u_{1,j} \to u_{1,j+1}$ ($0 \leq j \leq k-1$) and $u_{1,k} \to u_{1,0}$;
     - $u_{i,j} \to u_{i,j+1}$ ($2 \leq i \leq r,\; 0 \leq j \leq k-2$);
     - $u_{i,k-1} \to u_{j,0}$ ($2 \leq i, j \leq r,\; i \neq j$) and $u_{i,k-1} \to u_{1,0}$ ($2 \leq i \leq r$);
     - $u_{1,k-1} \to u_{j,0}$ ($2 \leq j \leq t+1$) and $u_{1,k} \to u_{j,0}$ ($t+2 \leq j \leq r$).

     Define $B'_{k;r,t} := (B_{k;r,t})^{\mathrm{rev}}$.
   - **$C_{k;r}$:** Same vertex set as $B_{k;r,0}$. Arcs are obtained from $B_{k;r,0}$ by replacing the arc $u_{1,k} \to u_{2,0}$ with $u_{1,k-1} \to u_{2,0}$ and replacing the arc $u_{2,k-1} \to u_{1,0}$ with $u_{2,k-1} \to u_{1,1}$.
   - **$D_{k;r}$:** Vertex set $\{u_{i,j} : 1 \leq i \leq r,\; 0 \leq j \leq k-1\} \cup \{w\}$. Arcs:
     - $u_{i,j} \to u_{i,j+1}$ ($1 \leq i \leq r,\; 0 \leq j \leq k-2$);
     - $u_{i,k-1} \to u_{j,0}$ for all $1 \leq i, j \leq r$ with $i \neq j$ and $\{i, j\} \neq \{1, 2\}$;
     - $u_{1,k-1} \to w$, $u_{2,k-1} \to w$, $w \to u_{1,0}$, and $w \to u_{2,0}$.
   - **$A_{2;r}$ (defined for $k = 2$ only):** Vertex set $\{u_{i,0}, u_{i,1} : 1 \leq i \leq r\} \cup \{w\}$. Arcs are all arcs of $G(2r, 2)$ together with $u_{1,0} \to w$ and $w \to u_{2,1}$.
6. **The non-uniqueness family $H_k$ ($k \geq 3$).** For every integer $k \geq 3$, define $H_k$ on $3k$ vertices consisting of six hub vertices $\{a_0, a_1, a_2, b_0, b_1, b_2\}$ together with $3(k-2)$ pairwise distinct internal path vertices $\{p_{c,j} : c \in \{0,1,2\},\; 1 \leq j \leq k-2\}$. Its $3k + 3$ arcs consist of:
   - the six hub arcs $a_0 \to b_0$, $a_0 \to b_1$, $a_1 \to b_0$, $a_1 \to b_1$, $a_2 \to b_2$, $a_2 \to a_1$; and
   - three internally vertex-disjoint directed paths of length $k - 1$: $b_0 \to p_{0,1} \to \dots \to p_{0,k-2} \to b_2$, $b_1 \to p_{1,1} \to \dots \to p_{1,k-2} \to a_2$, and $b_2 \to p_{2,1} \to \dots \to p_{2,k-2} \to a_0$.

## 3. Main Theorems

**Theorem 1 (Universal Linear-Error Bound, Explicit Polynomial Threshold, Source-and-Sink-Free Extremal Size, and Automatic Strong Connectivity).**
Let $k \geq 2$ be an integer, and define the explicit polynomial threshold
\[
N(k) := 10^5\, k^{23}.
\]
1. *(Universal linear-error upper bound)* For every integer $n \geq 1$ and every $k$-geodetic digraph $G$ of order $n$ with $\delta^+(G) \geq 1$ and $\delta^-(G) \geq 1$,
   \[
   |E(G)| \leq \frac{n^2}{k^2} + k^4 n.
   \]
2. *(Exact extremal size without strong connectivity)* For every integer $n \geq N(k)$, writing $n = kr + s$ with $r = \lfloor n/k \rfloor$ and $0 \leq s < k$,
   \[
   \operatorname{ex}(n; k) = \operatorname{ex}_{\geq 1}(n; k) = f(n, k) = r^2 + (k-2)r + 2s.
   \]
   Equivalently, every $k$-geodetic digraph of order $n \geq N(k)$ with size strictly greater than $f(n, k)$ contains either a source or a sink.
3. *(Automatic strong connectivity and $k \mid n$ uniqueness)* For every integer $n \geq N(k)$, every $k$-geodetic digraph $G$ of order $n$ with $\delta^+(G), \delta^-(G) \geq 1$ and $|E(G)| = f(n, k)$ is strongly connected. Moreover, if $k \mid n$ (i.e., $s = 0$), then $G \cong G(n, k)$.

**Theorem 2 (Exact Classification of Extremal Digraphs for $n = kr + 1$).**
Let $k \geq 2$ and let $n = kr + 1 \geq N(k) = 10^5 k^{23}$.
1. For every $k \geq 3$, a $k$-geodetic digraph $G$ of order $n = kr + 1$ with $\delta^+(G), \delta^-(G) \geq 1$ has size $f(kr+1, k) = r^2 + (k-2)r + 2$ if and only if $G$ is isomorphic to one of the following $2r$ digraphs:
   \[
   B_{k;r,0},\quad B_{k;r,r-1},\quad B_{k;r,t}\ (1 \leq t \leq r-2),\quad B'_{k;r,t}\ (1 \leq t \leq r-2),\quad C_{k;r},\quad D_{k;r}.
   \]
   By Theorem 1(3), these same $2r$ digraphs are also precisely the extremal strongly connected $k$-geodetic digraphs of order $n = kr + 1$ and size $f(kr+1, k)$. They are strongly connected, $k$-geodetic, and pairwise non-isomorphic; the four digraphs $B_{k;r,0}, B_{k;r,r-1}, C_{k;r}, D_{k;r}$ are self-converse.
2. For $k = 2$, the $2$-geodetic digraphs of order $n = 2r + 1 \geq N(2)$ with $\delta^+(G), \delta^-(G) \geq 1$ and size $f(2r+1, 2) = r^2 + 2$ — and, by Theorem 1(3), equally the extremal strongly connected $2$-geodetic digraphs of order $n$ — are precisely the $2r + 1$ pairwise non-isomorphic digraphs consisting of the $2r$ digraphs above together with the self-converse digraph $A_{2;r}$.

**Theorem 3 (Refutation of the Section 2 Table 1 Uniqueness Remark at $n = 3k$ and Extension to All $k \geq 3$).**
For every integer $k \geq 3$, the digraph $H_k$ has order $n = 3k$, size $m = 3k + 3 = \frac{n^2}{k^2} + \frac{(k-2)n}{k} = |E(G(3k, k))|$, is Hamiltonian (hence strongly connected), and is $k$-geodetic, while its underlying undirected graph $\overline{H_k}$ is not isomorphic to $\overline{G(3k, k)}$ (and hence $H_k \not\cong G(3k, k)$). In particular:
1. *(Direct counterexamples to the Section 2 Table 1 remark)* For all four $n = 3k$ entries of Table 1 in Section 2 of Tuite, Erskine, and Salia (arXiv:2102.04957v2, pp. 5–6) — namely $(k, n) \in \{(3, 9), (4, 12), (5, 15), (6, 18)\}$ — $H_k$ directly refutes the remark that the underlying undirected graph of $G(n, k)$ is the unique graph of size $\frac{n^2}{k^2} + \frac{(k-2)n}{k}$ admitting a strongly connected $k$-geodetic orientation.
2. *(Extension to all $k \geq 3$ and lower bound on $N_{\mathrm{uniq}}(k)$)* Extending the construction to every integer $k \geq 3$ shows, without presuming whether $\operatorname{ex}(3k; k) = 3k + 3$ or $\operatorname{ex}(3k; k) > 3k + 3$, that $G(3k, k)$ is not the unique extremal strongly connected $k$-geodetic digraph of order $3k$. Consequently, any threshold $N_{\mathrm{uniq}}(k)$ above which $G(n, k)$ is the unique extremal digraph for all multiples $n = kr \geq N_{\mathrm{uniq}}(k)$ (as in the eventual uniqueness statement of Conjecture 10) satisfies $N_{\mathrm{uniq}}(k) > 3k$ (so uniqueness among multiples of $k$ cannot begin before $n = 4k$).
