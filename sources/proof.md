# Proof of Theorems 1, 2, and 3

Fix an integer $k \geq 2$. Throughout, for $n \geq k + 1$ write $n = kr + s$ with $r = \lfloor n/k \rfloor$ and $0 \leq s < k$, set $R := n/k$, and write
\[
f(n, k) := r^2 + (k-2)r + 2s = r(k-1) + r(r-1) + 2s.
\]
In any $k$-geodetic digraph $G$, every directed walk of length at most $k$ is a simple directed path (a repeated vertex would yield a closed subwalk of length $1 \leq \ell \leq k$, contradicting uniqueness against the trivial walk of length $0$). A *chain* of order $b$ is a directed path on $b$ vertices indexed by positions $0, 1, \dots, b - 1$; we call position $0$ its *start* and position $b - 1$ its *end*.

**Overview of the synthesis architecture.** Section 1 verifies the lower-bound construction $f(n, k)$. Section 2 establishes the universal linear-error bound $|E(G)| \leq n^2/k^2 + k^4 n$ under positive semidegrees $\delta^+(G), \delta^-(G) \geq 1$ alone (Theorem 1(1)), using distance coloring to high-out-degree vertices and the depth-$k$ walk-tree identity. Section 3 turns this linear error into a fully explicit quantitative clean-chain extraction at $n \geq N(k) = 10^5 k^{23}$, producing $p \geq R - D_0 > \max(2, L_{\mathrm{safe}})$ clean chains $Q_1, \dots, Q_p$ and two $r$-element endpoint sets $A, B$ satisfying (P1)–(P3). Section 4 feeds these quantitative clean chains and endpoint sets directly into a directed Menger packing $P_1, \dots, P_r$ (absorbing all $p$ clean chains) and the coboundary/route-space inequality (11), proving $\operatorname{ex}_{\geq 1}(n; k) = f(n, k)$ (Theorem 1(2)). Analyzing equality in (11) then yields both the forced existence of a low-free route for every ordered pair $(P_i, P_j)$ ($i \neq j$) — which drives automatic strong connectivity by linking every vertex in both directions to the strongly connected component of clean chains (Theorem 1(3)) — and the exact $D_* + h = 1$ decomposition exhausting all extremal digraphs at $n = kr + 1$ (Theorem 2, Section 5). Section 6 proves Theorem 3 for $H_k$ at $n = 3k$.

---

## 1. Lower Bound Construction

For any $k \geq 2$ and $n = kr + s$ ($0 \leq s < k$) with $r \geq \max(2, s)$ (which holds for all $n \geq k^2$), take $s$ vertex-disjoint chains of order $k + 1$ and $r - s$ vertex-disjoint chains of order $k$. Add every arc from the end of each chain to the start of every other chain, together with the return arc from the end of each order-$(k+1)$ chain to its own start. (This is the permitted alternative in Definition 9(iii) of Tuite, Erskine, and Salia, arXiv:2102.04957v2, p. 5.)

- **Order and size:** The order is $s(k+1) + (r-s)k = kr + s = n$. The size is
  \[
  s k + (r - s)(k - 1) + r(r - 1) + s = r(k - 1) + r(r - 1) + 2s = f(n, k).
  \]
- **Strong connectivity:** Every chain end sends arcs to all other chain starts, and $r \geq 2$, so every vertex reaches every other.
- **$k$-geodecity:** Call the added arcs *jumps*. After traversing any jump into a chain start, a walk must follow at least $k - 1$ chain arcs before reaching a chain end, so any walk of length at most $k$ uses at most one jump. Two walks of length $\leq k$ with the same endpoints $u$ (on chain $i$) and $v$ (on chain $j$) cannot use $0$ jumps and $1$ jump respectively, because staying on chain $i$ requires $u$ to precede $v$, whereas returning along the unique self-jump on an order-$(k+1)$ chain takes at least $k + 1$ steps. Two walks using $0$ jumps coincide on the acyclic chain; two walks using $1$ jump must use the unique jump from chain $i$ to chain $j$, and therefore agree on their chain prefix and suffix.

Thus $\operatorname{ex}_{\geq 1}(n; k) \geq \operatorname{ex}(n; k) \geq f(n, k)$ for all $r \geq \max(2, s)$ (in particular, for all $n \geq N(k)$).

---

## 2. Proof of Theorem 1(1): Universal Linear-Error Upper Bound

Let $G = (V, E)$ be a $k$-geodetic digraph of order $n \geq 1$ with $\delta^+(G) \geq 1$ and $\delta^-(G) \geq 1$, and let $m = |E|$.

### Step 2.1. Maximum semidegree bound
Let $\Delta := \max_{v \in V} d^+(v)$. For any $u \in V$, because $\delta^+(G) \geq 1$, each $v \in N^+(u)$ begins a directed walk of length $k - 1$, yielding $k$ vertices along walks of lengths $1, \dots, k$ from $u$. By $k$-geodecity, all $k\,d^+(u)$ such vertices and $u$ itself (length $0$) are pairwise distinct. Hence $1 + k\,d^+(u) \leq n$, giving
\[
\Delta \leq \frac{n - 1}{k} < R,
\]
and by arc reversal $\max_{v \in V} d^-(v) \leq (n - 1)/k < R$.

### Step 2.2. Depth-$k$ walk tree identity
For any $u \in V$, the directed walks of length at most $k$ starting at $u$ form a rooted out-tree $T_k(u)$ of depth $k$ with distinct vertices of $G$ (since $\delta^+(G) \geq 1$). Let $L_t(u)$ be the vertex set at depth $t$ in $T_k(u)$ ($0 \leq t \leq k$), so $|L_0(u)| = 1$, $|L_1(u)| = d^+(u)$, and $|L_{t+1}(u)| = \sum_{w \in L_t(u)} d^+(w)$ for $0 \leq t \leq k - 1$. Therefore, for each $1 \leq s \leq k$,
\[
|L_s(u)| = |L_1(u)| + \sum_{t=1}^{s-1} \bigl(|L_{t+1}(u)| - |L_t(u)|\bigr) = d^+(u) + \sum_{t=1}^{s-1} \sum_{w \in L_t(u)} \bigl(d^+(w) - 1\bigr).
\]
Summing over $s = 1, \dots, k$ and adding $|L_0(u)| = 1$ gives
\[
|T_k(u)| = 1 + k\,d^+(u) + \sum_{t=1}^{k-1} (k - t) \sum_{w \in L_t(u)} \bigl(d^+(w) - 1\bigr) \leq n. \tag{1}
\]
Note that every term $d^+(w) - 1$ is non-negative because $\delta^+(G) \geq 1$.

### Step 2.3. Distance coloring and the variance bound
Set $D := \sqrt{n}$ and let $V_0 := \{v \in V : d^+(v) \geq D\}$.

- If $V_0 = \emptyset$, then $d^+(v) < \sqrt{n}$ for every $v \in V$, so
  \[
  m < n^{3/2} = \frac{n^2}{k^2} + \frac{k^2}{4} n - n\left(\frac{\sqrt{n}}{k} - \frac{k}{2}\right)^2 \leq \frac{n^2}{k^2} + \frac{k^2}{4} n < \frac{n^2}{k^2} + k^4 n.
  \]
- If $n < 4k^2$, then by Step 2.1,
  \[
  m \leq \frac{n(n - 1)}{k} < \frac{n^2}{k} < 4k n < k^4 n < \frac{n^2}{k^2} + k^4 n,
  \]
  since $k^3 \geq 8 > 4$ for every $k \geq 2$, giving $4k < k^4$.

Assume now that $V_0 \neq \emptyset$ and $n \geq 4k^2$ (so $D = \sqrt{n} \geq 2k \geq 4$). Define a coloring $c : V \to \{0, 1, \dots, k - 1\}$ by
\[
c(v) := \min\bigl(k - 1,\; \operatorname{dist}(v, V_0)\bigr),
\]
where $\operatorname{dist}(v, V_0)$ is the shortest directed path length from $v$ to $V_0$ ($\infty$ if none exists). Thus $c(v) = 0 \iff v \in V_0$, and every arc $u \to v$ satisfies $c(u) \leq c(v) + 1$; equivalently, traversing an arc forward decreases color by at most $1$, and traversing an arc backward increases color by at most $1$.

Let $V_c := \{v \in V : c(v) = c\}$ and $n_c := |V_c|$ for $0 \leq c \leq k - 1$, with $a := n_0 = |V_0| \geq 1$. Let $H_{\mathrm{arcs}}$ be the set of arcs $u \to v$ with $c(u) = 0$ and $c(v) = k - 1$, set $h := |H_{\mathrm{arcs}}|$, and define the deficit $E := R^2 - h$.

**Claim 2.1.** *Every walk of length at most $k$ contains at most one arc of $H_{\mathrm{arcs}}$. Consequently, $E \geq 0$ and*
\[
\sum_{c=0}^{k-1} (n_c - R)^2 \leq k(k - 1) E. \tag{2}
\]

*Proof.* If a walk of length $\leq k$ contained two arcs $u_1 \to v_1$ and $u_2 \to v_2$ of $H_{\mathrm{arcs}}$, the segment from $v_1$ ($c = k - 1$) to $u_2$ ($c = 0$) would decrease color by $k - 1$, requiring length $\geq k - 1$, so the walk would have length $\geq k + 1$, a contradiction.

For each arc $e = (u \to v) \in H_{\mathrm{arcs}}$ and each integer pair $(i, j)$ with $i, j \geq 0$ and $i + j \leq k - 2$, fix one backward walk of length $i$ ending at $u$ (using $\delta^- \geq 1$) and one forward walk of length $j$ starting at $v$ (using $\delta^+ \geq 1$). Their concatenation is a walk $W(e; i, j)$ of length $i + 1 + j \leq k - 1$ from a vertex $x$ with $c(x) \leq i$ to a vertex $y$ with $c(y) \geq k - 1 - j > i \geq c(x)$. If $W(e; i, j)$ and $W(e'; i', j')$ shared the same ordered endpoint pair $(x, y)$, then by $k$-geodecity they would be the exact same walk, and the unique arc of $H_{\mathrm{arcs}}$ on that walk would force $e = e'$ and $(i, j) = (i', j')$. Hence the $\binom{k}{2} h$ triples $(e, i, j)$ map injectively into ordered vertex pairs $(x, y)$ with $c(x) < c(y)$:
\[
\binom{k}{2} h \leq \sum_{0 \leq c < d \leq k - 1} n_c n_d = \frac{n^2 - \sum_{c=0}^{k-1} n_c^2}{2} = \frac{k - 1}{2k} n^2 - \frac{1}{2} \sum_{c=0}^{k-1} (n_c - R)^2.
\]
Multiplying by $2$ and substituting $n^2/k = k R^2$ and $h = R^2 - E$ yields (2), and in particular $E \geq 0$. $\square$

Set $C := \sqrt{k(k - 1)}$. By (2), $|n_c - R| \leq C\sqrt{E}$ for every $0 \leq c \leq k - 1$. Since $h \leq a\Delta$, $a \leq R + C\sqrt{E}$, and $\Delta \leq R$, we obtain
\[
R^2 - E = h \leq (R + C\sqrt{E})\Delta \leq R\Delta + C R\sqrt{E}.
\]
Dividing by $R$ and noting that $E \leq R^2$ implies $E/R \leq \sqrt{E}$, we get
\[
R - \Delta \leq \frac{E}{R} + C\sqrt{E} \leq (1 + C)\sqrt{E}. \tag{3}
\]

### Step 2.4. Bounding the remaining arcs via depth-$k$ walk trees
Partition $E(G) \setminus H_{\mathrm{arcs}}$ into $E_1$ (arcs $u \to v$ with $c(u) = 0$ and $c(v) \leq k - 2$) and $E_2$ (arcs $u \to v$ with $c(u) \geq 1$), with $m_1 := |E_1|$ and $m_2 := |E_2|$.

1. **Bound on $m_1$.** For each $u \in V_0$, let $b_1(u) := |\{v \in N^+(u) : c(v) \leq k - 2\}|$. For each such out-neighbour $v$, a shortest path of length $c(v) \leq k - 2$ from $v$ to $V_0$ cannot revisit $u$ (as $G$ has no closed walks of length $\leq k$) and thus exhibits a vertex $w \in V_0$ in the subtree of $T_k(u)$ rooted at $v$, at depth $t = 1 + c(v) \in \{1, \dots, k - 1\}$. Its contribution to (1) is $(k - t)(d^+(w) - 1) \geq D - 1$, and distinct $v \in N^+(u)$ yield disjoint subtrees of $T_k(u)$. Hence
   \[
   1 + k\,d^+(u) + b_1(u)(D - 1) \leq n.
   \]
   Summing over all $u \in V_0$, using $\sum_{u \in V_0} b_1(u) = m_1$ and $\sum_{u \in V_0} d^+(u) = h + m_1$, yields
   \[
   a + k(h + m_1) + m_1(D - 1) \leq a n \implies m_1(D + k - 1) \leq a(n - 1) - k h.
   \]
   Since $D + k - 1 > D$ (as $k \geq 2$) and
   \[
   a(n - 1) - k h < a k R - k(R^2 - E) = k R(a - R) + k E \leq n C\sqrt{E} + k E,
   \]
   and since $D = \sqrt{n} \geq 2k$ implies $k/D \leq 1/2$, we obtain
   \[
   m_1 \leq \frac{n C\sqrt{E} + k E}{D} \leq C\sqrt{n E} + \frac{1}{2} E. \tag{4}
   \]

2. **Bound on $m_2$.** Choose $u^* \in V$ with $d^+(u^*) = \Delta$, and let $I := \bigcup_{t=0}^{k-1} L_t(u^*)$ be the non-leaf vertices of $T_k(u^*)$. Every $w \in I$ has all $d^+(w)$ of its out-neighbours as distinct children in $T_k(u^*) \setminus \{u^*\}$, so
   \[
   |I \cap V_0|\,D + \sum_{w \in I \setminus V_0} d^+(w) \leq \sum_{w \in I} d^+(w) = |T_k(u^*)| - 1 \leq n - 1.
   \]
   In particular, $\sum_{w \in I \setminus V_0} d^+(w) \leq n - 1$ and $|I \cap V_0| \leq (n - 1)/D$. Moreover, $|I| \geq 1 + (k - 1)\Delta$ since $|L_t(u^*)| \geq |L_1(u^*)| = \Delta$ for $1 \leq t \leq k - 1$. Therefore
   \[
   |V \setminus (I \cup V_0)| = n - |I| - |V_0| + |I \cap V_0| \leq (n - 1) - (k - 1)\Delta - a + \frac{n - 1}{D}.
   \]
   Writing $n = (k - 1)R + R$ and using (3) and $R - a \leq C\sqrt{E}$ gives
   \[
   (n - 1) - (k - 1)\Delta - a < (k - 1)(R - \Delta) + (R - a) \leq \bigl((k - 1)(1 + C) + C\bigr)\sqrt{E}.
   \]
   Every vertex in $V \setminus (I \cup V_0)$ lies outside $V_0$ and hence has out-degree $< D$. Multiplying by $D = \sqrt{n}$ and adding $\sum_{w \in I \setminus V_0} d^+(w) \leq n - 1$ gives
   \[
   m_2 \leq 2(n - 1) + \bigl((k - 1)(1 + C) + C\bigr)\sqrt{n E}. \tag{5}
   \]

### Step 2.5. Completing the square
Adding $h = R^2 - E$, (4), and (5) yields
\[
m = h + m_1 + m_2 \leq R^2 - \frac{1}{2} E + 2n + K\sqrt{n E}, \tag{6}
\]
where $K := (k - 1)(1 + C) + 2C = (k - 1) + (k + 1)\sqrt{k(k - 1)}$. Completing the square $-\frac{1}{2}E + K\sqrt{nE} = -\frac{1}{2}(\sqrt{E} - K\sqrt{n})^2 + \frac{1}{2}K^2 n \leq \frac{1}{2}K^2 n$ gives
\[
m \leq \frac{n^2}{k^2} + \left(\frac{1}{2} K^2 + 2\right) n.
\]
We verify $\frac{1}{2} K^2 + 2 < k^4$ (equivalently $K^2 < 2k^4 - 4$) for every $k \geq 2$:
- For $k = 2$: $K = 1 + 3\sqrt{2}$, $K^2 = 19 + 6\sqrt{2} < 28 = 2\cdot 2^4 - 4$ (as $6\sqrt{2} = \sqrt{72} < 9$).
- For $k = 3$: $K = 2 + 4\sqrt{6}$, $K^2 = 100 + 16\sqrt{6} < 158 = 2\cdot 3^4 - 4$ (as $16\sqrt{6} = \sqrt{1536} < 40 < 58$).
- For $k = 4$: $K = 3 + 10\sqrt{3}$, $K^2 = 309 + 60\sqrt{3} < 508 = 2\cdot 4^4 - 4$ (as $60\sqrt{3} = \sqrt{10800} < 104 < 199$).
- For $k \geq 5$: since $k(k - 1) < (k - \frac{1}{2})^2$, we have
  \[
  K < (k - 1) + (k + 1)\left(k - \frac{1}{2}\right) = k^2 + \frac{3}{2} k - \frac{3}{2} < \frac{13}{10} k^2,
  \]
  because $\frac{3}{2} k \leq \frac{3}{10} k^2$ for $k \geq 5$. Hence $\frac{1}{2}K^2 + 2 < \frac{169}{200} k^4 + 2 < k^4$ since $\frac{31}{200}\cdot 5^4 = 96.875 > 2$.

This completes the proof of Theorem 1(1). $\square$

---

## 3. Quantitative Clean-Chain Extraction and Endpoint Sets $A, B$

Assume now that $k \geq 2$, $n = kr + s \geq N(k) = 10^5 k^{23}$ ($0 \leq s < k$), and $G = (V, E)$ is a $k$-geodetic digraph of order $n$ with $\delta^+(G), \delta^-(G) \geq 1$ and size $m \geq f(n, k) = r^2 + (k - 2)r + 2s$.

Define the explicit polynomials in $k$:
\[
A_0 := (2k^2 + 3k)^2, \quad M_1 := k\left(1 + \binom{k}{2}\right) A_0, \quad J_1 := (12k - 7) M_1, \quad D_0 := (2k + 1)(k + 1) J_1.
\]

**Lemma 3.1 (Explicit threshold dominance).** *For every integer $k \geq 2$,*
\[
D_0 + \frac{5}{2} k^2 D_0^2 + 2 < 10^5 k^{22} = \frac{N(k)}{k}.
\]

*Proof.* For $k \in \{2, 3, 4\}$, direct exact evaluation of the left-hand side divided by $k^{22}$ gives:
- $k = 2$: $A_0 = 196$, $M_1 = 784$, $J_1 = 13328$, $D_0 = 199920$, and $(D_0 + \frac{5}{2}\cdot 4 D_0^2 + 2)/2^{22} < 95292 < 10^5$;
- $k = 3$: $A_0 = 729$, $M_1 = 8748$, $J_1 = 253692$, $D_0 = 7103376$, and $(D_0 + \frac{5}{2}\cdot 9 D_0^2 + 2)/3^{22} < 36179 < 10^5$;
- $k = 4$: $A_0 = 1936$, $M_1 = 54208$, $J_1 = 2222528$, $D_0 = 100013760$, and $(D_0 + \frac{5}{2}\cdot 16 D_0^2 + 2)/4^{22} < 22744 < 10^5$.

For $k \geq 5$, we have $2k^2 + 3k \leq \frac{13}{5} k^2$ (so $A_0 \leq 6.76 k^4$), $1 + \binom{k}{2} = \frac{k^2 - k + 2}{2} \leq \frac{1}{2} k^2$ (so $M_1 \leq 3.38 k^7$), $12k - 7 < 12k$ (so $J_1 < 40.56 k^8$), and $(2k + 1)(k + 1) \leq \frac{11}{5} k \cdot \frac{6}{5} k = 2.64 k^2$ (so $D_0 < 107.1 k^{10}$). Hence
\[
D_0 + \frac{5}{2} k^2 D_0^2 + 2 < \left(1 + \frac{5}{2}\cdot 107.1^2\right) k^{22} < 28678\, k^{22} < 10^5 k^{22}. \qquad \square
\]

In particular, since $N(k)/k = 10^5 k^{22}$ is an integer, $R = n/k \geq 10^5 k^{22}$ implies $n \geq 4k^2$ (indeed $n > 4k^4$), $R > D_0 > \max(2, k - 1) M_1$, $R - D_0 > \frac{5}{2} k^2 D_0^2 + 2$, and
\[
r = \lfloor R \rfloor \geq 10^5 k^{22} \geq \max(4, k).
\]

### Step 3.1. Linear bound on the deficit $E$
First, $V_0 \neq \emptyset$: if $V_0 = \emptyset$, then $m < n^{3/2} < \frac{n^2}{2k^2}$ (since $n > 4k^4$), whereas $f(n, k) \geq r^2 > (R - 1)^2 > \frac{1}{2} R^2 = \frac{n^2}{2k^2}$, contradicting $m \geq f(n, k)$.

Next, compare $R^2$ and $f(n, k)$:
\[
R^2 - f(n, k) = \left(r + \frac{s}{k}\right)^2 - \bigl(r^2 + (k - 2)r + 2s\bigr) = \left(\frac{2s}{k} - (k - 2)\right) r + \frac{s^2}{k^2} - 2s.
\]
- For $k = 2$: if $s = 0$, then $n = 2r$ and $R^2 - f(n, 2) = 0 < r = \frac{n}{2}$; if $s = 1$, then $n = 2r + 1$ and $R^2 - f(n, 2) = r - \frac{7}{4} < r + \frac{1}{2} = \frac{n}{2}$.
- For $k \geq 3$: $\frac{2s}{k} - (k - 2) \leq 2 - \frac{2}{k} - k + 2 \leq \frac{1}{3}$ and $\frac{s^2}{k^2} - 2s \leq 0$ for all $0 \leq s < k$, so $R^2 - f(n, k) \leq \frac{r}{3} < \frac{n}{2}$.

Hence $R^2 - m \leq R^2 - f(n, k) < \frac{n}{2}$. Substituting into (6) gives
\[
\frac{1}{2} E \leq (R^2 - m) + 2n + K\sqrt{n E} \leq \frac{5}{2} n + K\sqrt{n E},
\]
so $E - 2K\sqrt{n}\sqrt{E} - 5n \leq 0$. Solving this quadratic in $\sqrt{E}$ yields
\[
\sqrt{E} \leq \left(K + \sqrt{K^2 + 5}\right)\sqrt{n} < (2K + 1)\sqrt{n}.
\]
Because $K < k^2 + \frac{3}{2} k - \frac{3}{2}$ for all $k \geq 2$ (as $\sqrt{k(k-1)} < k - \frac{1}{2}$), we have $2K + 1 < 2k^2 + 3k - 2 < 2k^2 + 3k$, and therefore
\[
E \leq A_0 n = k A_0 R. \tag{7}
\]

### Step 3.2. Constant-error stability of every color class
By Claim 2.1, the $\binom{k}{2} h$ walks $W(e; i, j)$ of length $\leq k - 1$ cover $\binom{k}{2} h$ strictly color-increasing ordered pairs $(x, y)$ ($c(x) < c(y)$), leaving at most
\[
\sum_{0 \leq c < d \leq k - 1} n_c n_d - \binom{k}{2} h = \binom{k}{2} E - \frac{1}{2} \sum_{c=0}^{k-1} (n_c - R)^2 \leq \binom{k}{2} E
\]
strictly color-increasing pairs unused.

Fix any color $c \in \{0, 1, \dots, k - 1\}$. For each arc $e = (u \to v) \in H_{\mathrm{arcs}}$, concatenate a backward walk of length $c$ ending at $u$ with $e$ and a forward walk of length $k - 1 - c$ starting at $v$. This produces a walk $W_c(e)$ of length exactly $k$ from some $x$ with $c(x) \leq c$ to some $y$ with $c(y) \geq c$, so $c(x) \leq c \leq c(y)$ and $x \neq y$ (no closed walk of length $k$). By $k$-geodecity and Claim 2.1, the $h$ ordered pairs $(x, y)$ obtained from $W_c(e)$ ($e \in H_{\mathrm{arcs}}$) are pairwise distinct and disjoint from all $\binom{k}{2} h$ pairs used by the shorter walks $W(e'; i, j)$. Each such pair either has $c(x) = c(y) = c$ (at most $n_c(n_c - 1)$ pairs) or is an unused strictly color-increasing pair (at most $\binom{k}{2} E$ pairs). Consequently,
\[
n_c^2 > n_c(n_c - 1) \geq h - \binom{k}{2} E = R^2 - \left(1 + \binom{k}{2}\right) E \geq R^2 - M_1 R.
\]
For every $c$, if $n_c \leq R$ then $(R - n_c) R \leq (R - n_c)(R + n_c) = R^2 - n_c^2 \leq M_1 R$, giving $R - n_c \leq M_1$ (and trivially so if $n_c > R$). Since $\sum_{c=0}^{k-1} (n_c - R) = 0$, every $d \in \{0, \dots, k - 1\}$ satisfies
\[
R - M_1 \leq n_d \leq R + (k - 1) M_1. \tag{8}
\]

### Step 3.3. Extracting $p \geq R - D_0$ clean chains
A chain of order $k$ is called **clean** if every vertex other than its end has out-degree $1$ in $G$ and every vertex other than its start has in-degree $1$ in $G$.

By (8), (7), $R \geq (k - 1) M_1$, and $k A_0 \leq M_1$, the number of non-arcs from $V_0$ to $V_{k-1}$ satisfies
\[
n_0 n_{k-1} - h \leq \bigl(R + (k - 1) M_1\bigr)^2 - (R^2 - E) = 2(k - 1) M_1 R + (k - 1)^2 M_1^2 + E \leq 2(k - 1) M_1 R + (k - 1)^2 M_1^2 + k A_0 R \leq (3k - 2) M_1 R.
\]
Define
\[
V_0^{\mathrm{good}} := \left\{u \in V_0 : |V_{k-1} \setminus N^+(u)| < \frac{1}{2} n_{k-1}\right\}, \qquad
V_{k-1}^{\mathrm{good}} := \left\{v \in V_{k-1} : |V_0 \setminus N^-(v)| < \frac{1}{2} n_0\right\}.
\]
Since $R \geq 2 M_1$, (8) gives $n_0, n_{k-1} \geq R/2$, so
\[
|V_0 \setminus V_0^{\mathrm{good}}| \leq \frac{(3k - 2) M_1 R}{\frac{1}{2} n_{k-1}} \leq 4(3k - 2) M_1,
\qquad
|V_{k-1} \setminus V_{k-1}^{\mathrm{good}}| \leq 4(3k - 2) M_1.
\]
Thus $|V_0^{\mathrm{good}}|, |V_{k-1}^{\mathrm{good}}| \geq R - M_1 - 4(3k - 2) M_1 = R - J_1$.

Notice that any two vertices of $V_{k-1}^{\mathrm{good}}$ share a common in-neighbour in $V_0$, and any two vertices of $V_0^{\mathrm{good}}$ share a common out-neighbour in $V_{k-1}$. For each $v \in V_{k-1}^{\mathrm{good}}$, choose one forward chain $Q(v)$ of order $k$ starting at $v$ (using $\delta^+ \geq 1$).

1. **Disjointness:** If $Q(v_1)$ and $Q(v_2)$ ($v_1 \neq v_2$) met at a vertex $z$, a common in-neighbour $u \in V_0$ of $v_1, v_2$ would have two distinct walks $u \to v_1 \leadsto z$ and $u \to v_2 \leadsto z$ of length $\leq k$, impossible.
2. **Ends in $V_0^{\mathrm{good}}$:** Because $c(v) = k - 1$ and each forward step decreases color by at most $1$, the first $k - 1$ vertices of $Q(v)$ have color $\geq 1$ and cannot lie in $V_0$. The union $\mathcal{Q} = \bigcup_{v \in V_{k-1}^{\mathrm{good}}} V(Q(v))$ has size $k |V_{k-1}^{\mathrm{good}}| \geq k(R - J_1) = n - k J_1$, so at most $k J_1$ vertices of $V_0^{\mathrm{good}}$ lie outside $\mathcal{Q}$. Every vertex of $V_0^{\mathrm{good}} \cap \mathcal{Q}$ must be the end of some $Q(v)$. Let $\mathcal{F}_0$ be the subfamily of chains $Q(v)$ ending in $V_0^{\mathrm{good}}$; then
   \[
   |\mathcal{F}_0| = |V_0^{\mathrm{good}} \cap \mathcal{Q}| \geq (R - J_1) - k J_1 = R - (k + 1) J_1.
   \]
3. **Discarding non-clean chains:** Let $U_0 := \bigcup_{Q \in \mathcal{F}_0} V(Q)$, so $|V \setminus U_0| = n - k|\mathcal{F}_0| \leq k(k + 1) J_1$. Suppose a non-last vertex $x$ (at position $\ell \leq k - 2$) of $Q \in \mathcal{F}_0$ has an extra out-arc $x \to y$ not on $Q$.
   - If $y \in V(Q')$ for some $Q' \in \mathcal{F}_0$ (possibly $Q' = Q$), pick $u \in V_0$ sending arcs to the starts $v, v'$ of $Q, Q'$ (if $Q' = Q$, any $u \in V_0 \cap N^-(v)$). Then $u \to v \leadsto x \to y$ (length $\ell + 2 \leq k$) and $u \to v' \leadsto y$ along $Q'$ (length $\leq k$) are two distinct walks from $u$ to $y$, contradicting $k$-geodecity. Hence $y \in V \setminus U_0$.
   - If two distinct chains $Q_1, Q_2 \in \mathcal{F}_0$ each sent an extra out-arc from a non-last vertex to the same $y \in V \setminus U_0$, a common in-neighbour $u \in V_0$ of their starts would again have two distinct walks of length $\leq k$ to $y$, a contradiction. Thus at most $|V \setminus U_0|$ chains in $\mathcal{F}_0$ have an extra out-arc from a non-last vertex.
   - By exact reversal (using common out-neighbours in $V_{k-1}$ of ends in $V_0^{\mathrm{good}}$), at most $|V \setminus U_0|$ chains in $\mathcal{F}_0$ have an extra in-arc to a non-first vertex.

Deleting all such spoiled chains from $\mathcal{F}_0$ leaves a family $\mathcal{F} = \{Q_1, \dots, Q_p\}$ of $p$ pairwise vertex-disjoint **clean** chains of order $k$, with
\[
p \geq |\mathcal{F}_0| - 2|V \setminus U_0| \geq R - (k + 1) J_1 - 2k(k + 1) J_1 = R - D_0.
\]
Write $q := r - p \geq 0$ (since $kp \leq n < k(r + 1)$), let $a_i, e_i$ be the start and end of $Q_i$, and let $X := V \setminus \bigcup_{i=1}^p V(Q_i)$. Then $t := |X| = n - kp = kq + s \leq k D_0$.

### Step 3.4. Safe arcs and construction of the $r$-sets $A$ and $B$
Because each $Q_i$ is clean, the only arcs leaving $V(Q_i)$ leave from $e_i$, the only arcs entering $V(Q_j)$ enter at $a_j$, and no arc $e_i \to a_i$ exists (it would close a $k$-cycle). Let $D_{\mathrm{miss}}$ be the number of missing off-diagonal arcs $e_i \to a_j$ ($1 \leq i, j \leq p$, $i \neq j$).

Call an arc $e_i \to x$ ($x \in X$) **safe** if there is no walk of length $\leq k - 1$ from $x$ to $\{a_1, \dots, a_p\}$, and **unsafe** otherwise. Dually, call $y \to a_j$ ($y \in X$) **safe** if there is no walk of length $\leq k - 1$ from $\{e_1, \dots, e_p\}$ to $y$, and **unsafe** otherwise. Let $S^+(i) := \{x \in X : e_i \to x \text{ is safe}\}$ and $S^-(j) := \{y \in X : y \to a_j \text{ is safe}\}$.

1. **Bounding safe arcs:** For fixed $i$, each $x \in S^+(i)$ begins a forward walk of length $k - 1$ that never hits $\{a_1, \dots, a_p\}$ (by safety) and therefore stays entirely inside $X$. By $k$-geodecity from $e_i$, these $k$-vertex sets are pairwise disjoint subsets of $X$, so $k|S^+(i)| \leq |X| = kq + s < k(q + 1)$, giving $|S^+(i)| \leq q$. Dually, $|S^-(j)| \leq q$ for every $j$. Define the total safe-arc deficit
   \[
   L_{\mathrm{safe}} := \sum_{i=1}^p \bigl(q - |S^+(i)|\bigr) + \sum_{j=1}^p \bigl(q - |S^-(j)|\bigr) \geq 0.
   \]
2. **Charging unsafe arcs against $D_{\mathrm{miss}}$:** Let $\mathcal{W}$ be the set of all directed walks $W$ of length $\ell \in \{0, 1, \dots, k - 2\}$ lying entirely inside $X$ (from some $x \in X$ to some $y \in X$) for which both $P(W) := \{i \in \{1, \dots, p\} : e_i \to x\}$ and $Q(W) := \{j \in \{1, \dots, p\} : y \to a_j\}$ are nonempty.
   - If $e_i \to x$ is unsafe, take a shortest walk from $x$ to $\{a_1, \dots, a_p\}$ (length $1 \leq d \leq k - 1$). Since chains are entered only at their starts, deleting its final arc $y \to a_j$ leaves a walk $W \in \mathcal{W}$ starting at $x$ with $i \in P(W)$ and $j \in Q(W)$. Dually, every unsafe $y \to a_j$ has $j \in Q(W)$ for some $W \in \mathcal{W}$. Hence the total number of unsafe arcs (in both directions) is at most $\sum_{W \in \mathcal{W}} (|P(W)| + |Q(W)|)$.
   - For each $W \in \mathcal{W}$ and each $(i, j) \in P(W) \times Q(W)$ with $i \neq j$, the walk $e_i \to W \to a_j$ has length $\ell + 2 \leq k$. By $k$-geodecity, the direct arc $e_i \to a_j$ is missing, and no two distinct walks $W \neq W'$ in $\mathcal{W}$ can forbid the same pair $(i, j)$. Therefore
     \[
     D_{\mathrm{miss}} \geq \sum_{W \in \mathcal{W}} \bigl(|P(W)|\,|Q(W)| - |P(W) \cap Q(W)|\bigr).
     \]
   - For any nonempty finite sets $P, Q$, assuming without loss of generality that $|P| \leq |Q|$ (so $|P \cap Q| \leq |P|$): if $|P| = 1$ then $|P| + |Q| - |P||Q| + |P \cap Q| = 1 + |P \cap Q| \leq 2$, while if $|P| \geq 2$ then $|Q| \geq 2$ and $|P| + |Q| - |P||Q| + |P \cap Q| \leq 2|P| + |Q| - |P||Q| = 2 - (|P| - 1)(|Q| - 2) \leq 2$.
   - By $k$-geodecity, each ordered pair $(x, y) \in X \times X$ admits at most one walk in $\mathcal{W}$, so $|\mathcal{W}| \leq t^2$.

   Combining these bounds gives $(\text{unsafe arcs}) - D_{\mathrm{miss}} \leq 2|\mathcal{W}| \leq 2 t^2$.
3. **Arc count and attainment:** Since $G$ has no loops and no $2$-cycles, there are at most $\binom{t}{2} \leq \frac{1}{2} t^2$ arcs with both endpoints in $X$. Summing all arcs of $G$ yields
   \[
   m \leq p(k - 1) + \bigl(p(p - 1) - D_{\mathrm{miss}}\bigr) + (2pq - L_{\mathrm{safe}}) + (D_{\mathrm{miss}} + 2t^2) + \frac{1}{2} t^2
   = r^2 + (k - 2)r - q^2 - (k - 2)q - L_{\mathrm{safe}} + \frac{5}{2} t^2.
   \]
   Since $m \geq f(n, k) = r^2 + (k - 2)r + 2s$ and $q^2 + (k - 2)q + 2s \geq 0$, we obtain $L_{\mathrm{safe}} \leq \frac{5}{2} t^2$. By Lemma 3.1,
   \[
   p \geq R - D_0 > \frac{5}{2} k^2 D_0^2 + 2 \geq \frac{5}{2} t^2 + 2,
   \]
   so in particular $p > L_{\mathrm{safe}}$ and $p \geq 2$. Because $L_{\mathrm{safe}} < p$, there exist indices $i^*, j^* \in \{1, \dots, p\}$ attaining $|S^+(i^*)| = q$ and $|S^-(j^*)| = q$.

Define the two $r$-element vertex sets
\[
A := \{a_1, \dots, a_p\} \cup S^+(i^*), \qquad B := \{e_1, \dots, e_p\} \cup S^-(j^*).
\]

**Lemma 3.2 (Endpoint properties).** *The sets $A, B \subseteq V$ have $|A| = |B| = r$ and satisfy:*
- **(P1)** *All walks of lengths $0, 1, \dots, k - 1$ starting in $A$ have distinct terminal vertices (even across different starts in $A$).*
- **(P2)** *All walks of lengths $0, 1, \dots, k - 1$ ending in $B$ have distinct initial vertices (even across different ends in $B$).*
- **(P3)** *Every directed walk from $A$ to $B$ has length at least $k - 1$.*

*Proof.* For (P1): because each $Q_i$ is clean, walks of length $\leq k - 1$ from $a_i$ follow $Q_i$ uniquely and stay inside $\bigcup_{i=1}^p V(Q_i)$ with distinct terminal vertices. By safety of $e_{i^*} \to x$, walks of length $\leq k - 1$ from $x \in S^+(i^*)$ cannot hit $\{a_1, \dots, a_p\}$ and hence stay inside $X$; prefixing them by $e_{i^*} \to x$ produces walks of length $\leq k$ from $e_{i^*}$, whose terminal vertices are pairwise distinct by $k$-geodecity. Property (P2) is the exact reversal using $S^-(j^*)$. For (P3): a walk from $a_i$ must traverse all $k - 1$ arcs of $Q_i$ before reaching $e_i$ or leaving $Q_i$; a walk from $x \in S^+(i^*)$ cannot reach any $e_j$ in $< k$ steps because it cannot even reach $a_j$ in $\leq k - 1$ steps; and a walk $W$ of length $\leq k - 2$ from $x \in S^+(i^*)$ to $y \in S^-(j^*)$ would give a walk $e_{i^*} \to x \xrightarrow{W} y$ of length $\leq k - 1$, contradicting safety of $y \to a_{j^*}$. $\square$

---

## 4. Menger Packing, Route-Space Bound, and Proof of Theorem 1(2)–(3)

We now link the quantitative clean-chain extraction of Section 3 directly to the route-space linear algebra: we use only $\delta^+(G), \delta^-(G) \geq 1$, $k$-geodecity, the $p \geq 2$ extracted clean chains $Q_1, \dots, Q_p$, and the $r$-sets $A, B$ satisfying (P1)–(P3).

### Step 4.1. Menger packing of $r$ disjoint $A$-to-$B$ paths
Choose one forward chain of order $k$ from each $a \in A$ (using $\delta^+ \geq 1$) and one backward chain of order $k$ ending at each $b \in B$ (using $\delta^- \geq 1$). By (P1) and (P2), each family is internally vertex-disjoint. Let $Z \subseteq V$ be any vertex cut meeting every directed path from $A$ to $B$ (allowing $Z$ to intersect $A \cup B$). Truncate each forward chain strictly before its first vertex in $Z$ (retaining the whole chain if it avoids $Z$), and truncate each backward chain strictly after its last vertex in $Z$ in forward order. The unions of the retained forward and backward portions are disjoint, else they would form an $A$-to-$B$ walk avoiding $Z$. If a vertex $z \in Z$ is the truncation point of both a forward chain (at position $i$) and a backward chain (at position $j$, both numbered $0, \dots, k - 1$ in forward order), then concatenating the prefix to $z$ and suffix from $z$ gives an $A$-to-$B$ walk of length $i + (k - 1 - j) \geq k - 1$ by (P3), so $i \geq j$; the total number of discarded vertices across both chains is $(k - i) + (j + 1) \leq k + 1$. A one-sided truncation discards at most $k$ vertices. Including $|Z|$ itself yields
\[
n \geq 2kr - (k + 1)|Z| + |Z| = 2kr - k|Z|.
\]
Since $n = kr + s < k(r + 1)$, this forces $|Z| \geq r$. By the directed vertex form of Menger's theorem, there exist $r$ pairwise vertex-disjoint paths from $A$ to $B$.

Choose $r$ pairwise vertex-disjoint $A$-to-$B$ paths $P_1, \dots, P_r$ of **minimum total length**.

**Observation 4.1.** *Every clean chain $Q_i$ ($1 \leq i \leq p$) is one of the paths $P_1, \dots, P_r$.*
Indeed, since $|A| = |B| = r$, every $a_i \in A$ starts some $P_\alpha$ and every $e_i \in B$ ends some $P_\beta$. Because $Q_i$ is clean, every non-last vertex of $Q_i$ has out-degree $1$, so $P_\alpha$ must traverse $Q_i$ to $e_i$; by vertex-disjointness of $P_1, \dots, P_r$, we must have $\alpha = \beta$ and $P_\alpha = Q_i$.

By (P3), each $P_i$ has order $k + d_i$ with $d_i \geq 0$ (indexed $0, 1, \dots, K_i$ where $K_i := k - 1 + d_i$). Set $D_* := \sum_{i=1}^r d_i$ and $H := V \setminus \bigcup_{i=1}^r V(P_i)$, of size $h := |H| = s - D_* \leq s < k$. Because $G$ has no directed cycles of length $\leq k$ and $|H| < k$, the induced subdigraph $G[H]$ is **acyclic**. Since $\delta^+(G), \delta^-(G) \geq 1$ and $G[H]$ is finite and acyclic, every $w \in H$ has a directed path in from $\bigcup_i V(P_i)$ and a directed path out to $\bigcup_j V(P_j)$ with all internal vertices in $H$.

Call arcs along $P_1, \dots, P_r$ *chain arcs*, and all other arcs *nonchain arcs*. A **route** is a positive-length walk of nonchain arcs starting at $(i, x)$ on $P_i$ and ending at $(j, y)$ on $P_j$, with all internal vertices in $H$ (direct nonchain arcs have length $\ell = 1$). Every route has length $\ell \leq h + 1 \leq k$ because $G[H]$ is acyclic.

### Step 4.2. Route position inequalities, low points, and high points
For any route of length $\ell$ from $(i, x)$ to $(j, y)$, we claim
\[
x \geq k - \ell, \qquad y \leq d_j + \ell - 1. \tag{9}
\]
Indeed, if $y < k$, then the chain prefix to $(i, x)$ followed by the route is a walk of length $x + \ell$ from $A$ to $(j, y)$ distinct from the chain walk of length $y < k$ from $(j, 0)$, so (P1) forces $x + \ell \geq k$. Dually, if $x \geq d_i$, then (P2) forces $\ell + (K_j - y) \geq k$, i.e. $y \leq d_j + \ell - 1$. If instead $y \geq k$, then since $d_j + \ell \leq d_j + h + 1 \leq s + 1 \leq k$, we have $y \geq d_j + \ell$, forcing $x < d_i$. If $i \neq j$, the walk from $(i, 0)$ through the route to $(j, K_j)$ would have length $x + \ell + (K_j - y) \leq (d_i - 1) + (h + 1) + (d_j - 1) = d_i + d_j + h - 1 \leq s - 1 < k - 1$, contradicting (P3). If $i = j$, the route would replace the segment $(i, x) \leadsto (i, y)$ of length $y - x > k - d_i \geq h + 1 \geq \ell$ by a strictly shorter path through $H$, contradicting minimum total length of $P_1, \dots, P_r$. Thus $y < k$, hence $x \geq k - \ell \geq d_i$, proving (9).

Define $u := \max(k - 1 - x, 0)$ and $v := \max(y - d_j, 0)$; by (9), $0 \leq u, v \leq \ell - 1$. For an internal vertex $w \in H$ at step $a \in \{1, \dots, \ell - 1\}$ of the route, define its initial and remaining lengths along the induced $A$-to-$B$ walk:
\[
L(w) := x + a, \qquad R(w) := \ell - a + K_j - y.
\]
Call $w$ a **low point** of the route if $\max(L(w), R(w)) \leq k - 1$, and a **high point** if $\min(L(w), R(w)) \geq k$. Low points correspond precisely to integers $a \in \{1, \dots, \ell - 1\}$ with $\ell + d_j - y \leq a \leq k - 1 - x$. Because (9) guarantees $\ell + d_j - y \geq 1$ and $k - 1 - x \leq \ell - 1$, every integer in $[\ell + d_j - y,\; k - 1 - x]$ automatically lies in $\{1, \dots, \ell - 1\}$. Hence:
- the exact number of low points on the route is
  \[
  \max\bigl(0,\; (k - 1 - x) - (\ell + d_j - y) + 1\bigr) = \max\bigl(0,\; 2k - 1 - L(w) - R(w)\bigr)
  \]
  for any internal vertex $w$ (independent of $a$ since $L(w) + R(w) = x + \ell + K_j - y$);
- a route with no low points satisfies $(k - 1 - x) + (y - d_j) \leq \ell - 1$, and since $u, v \leq \ell - 1$ by (9), checking the signs of $k - 1 - x$ and $y - d_j$ yields $u + v \leq \ell - 1$.

For a **return** ($i = j$), we claim
\[
x - y \geq k + 1 - \ell. \tag{10}
\]
By (9), $y - x \leq d_i + 2\ell - 1 - k \leq \ell - 1$. If $y > x$, the chain segment $(i, x) \leadsto (i, y)$ (length $\leq \ell - 1 < k$) would compete with the route (length $\ell \leq k$); if $y = x$, the route is a closed walk of length $\ell \leq k$, impossible. Hence $y < x$, and concatenating the route with the chain segment $(i, y) \leadsto (i, x)$ produces a directed cycle of length $\ell + x - y \geq k + 1$, proving (10). On any return, $L(w) + R(w) = x + \ell + K_i - y \geq 2k + d_i$, so returns have no low points; moreover, when $d_i = 0$, $a := k - x$ satisfies $1 \leq a \leq \ell - 1$ (by $x \leq k - 1$ and (10)) and gives $L(w) = k$ and $R(w) = \ell - (k - x) + (k - 1 - y) = \ell + x - y - 1 \geq k$, so every return with $d_i = 0$ has at least one high point.

### Step 4.3. Uniqueness comparisons for routes
1. **Unique prefixes and suffixes:** For any $w \in H$ and any path $P_i$, all route prefixes from $P_i$ to $w$ coincide (including departure position). Otherwise, take two distinct route prefixes $\pi_1, \pi_2$ from $P_i$ to $w$, and let $z \in H$ be the first vertex of $H$ along $\pi_1$ that also lies on $\pi_2$ (well-defined because $w \in V(\pi_1) \cap V(\pi_2) \cap H$). Let $\pi_1', \pi_2'$ be the truncations of $\pi_1, \pi_2$ from $P_i$ to $z$, of lengths $a_1, a_2 \geq 1$, leaving $P_i$ at positions $x_1, x_2$ (without loss of generality $x_1 \leq x_2$).
   - **If $\pi_1' \neq \pi_2'$:** Choose any route suffix $\sigma$ of length $b \geq 1$ from $z$ to $\bigcup_j V(P_j)$ inside $H$ (exists by $\delta^+ \geq 1$ and acyclicity of $G[H]$). By choice of $z$, the internal $H$-vertices of $\pi_1'$ and $\pi_2'$ are disjoint, and by acyclicity of $G[H]$ the suffix $\sigma$ avoids all vertices strictly before $z$ on both $\pi_1'$ and $\pi_2'$. Hence $(a_1 - 1) + (a_2 - 1) + b \leq h$, i.e. $a_1 + a_2 + b \leq h + 2$. Applying (9) to the route $\pi_1' \cdot \sigma$ gives $x_1 \geq k - a_1 - b$, so the walk from $(i, x_1)$ along $P_i$ to $(i, x_2)$ followed by $\pi_2'$ has length
     \[
     (x_2 - x_1) + a_2 \leq K_i - x_1 + a_2 \leq (k - 1 + d_i) - (k - a_1 - b) + a_2 = d_i + a_1 + a_2 + b - 1 \leq d_i + h + 1 \leq k.
     \]
     Meanwhile $\pi_1'$ has length $a_1 \leq h < k$, and the two walks from $(i, x_1)$ to $z$ are distinct (if $x_1 < x_2$, one enters $H$ immediately while the other steps along $P_i$; if $x_1 = x_2$, they are $\pi_1' \neq \pi_2'$). This contradicts $k$-geodecity.
   - **If $\pi_1' = \pi_2'$:** Since $\pi_1 \neq \pi_2$, their remaining suffixes from $z$ to $w$ are two distinct directed paths inside the acyclic subdigraph $G[H]$, each of length at most $h - 1 < k$, again contradicting $k$-geodecity.

   By arc reversal (swapping $A \leftrightarrow B$ and reversing $P_1, \dots, P_r$), for each $w \in H$ and $P_j$, the route suffix from $w$ to $P_j$ is unique. In particular, distinct routes for the same ordered pair $(P_i, P_j)$ have disjoint interiors in $H$.
2. **Low-free routes and returns:** Consider two distinct routes $R_1, R_2$ for the same ordered pair $(P_i, P_j)$, of lengths $\ell_1, \ell_2$ from $(i, x_1), (i, x_2)$ to $(j, y_1), (j, y_2)$. Since their interiors are disjoint in $H$, $(\ell_1 - 1) + (\ell_2 - 1) \leq h$. Extend each by chain arcs to run from $\min(x_1, x_2)$ on $P_i$ to $\max(y_1, y_2)$ on $P_j$; the resulting walks are distinct because their nonchain subwalks $R_1, R_2$ differ.
   - If $i \neq j$ and neither route has a low point, then $u_2 + v_2 \leq \ell_2 - 1$, where $u_2 = \max(k - 1 - x_2, 0) \geq k - 1 - x_2$ and $v_2 = \max(y_2 - d_j, 0) \geq y_2 - d_j$. Extending $R_1$ adds
     \[
     (x_1 - x_2)_+ + (y_2 - y_1)_+ \leq (K_i - x_2) + y_2 = \bigl(d_i + (k - 1 - x_2)\bigr) + \bigl(d_j + (y_2 - d_j)\bigr) \leq d_i + u_2 + d_j + v_2 \leq d_i + d_j + \ell_2 - 1,
     \]
     giving total length $\leq \ell_1 + \ell_2 - 1 + d_i + d_j \leq h + 1 + d_i + d_j \leq s + 1 \leq k$. By symmetry, the extended $R_2$ also has length $\leq k$, contradicting $k$-geodecity.
   - If $i = j$, extending $R_1$ on at most one side costs at most $K_i - (k - \ell_2) = d_i + \ell_2 - 1$ (on the departure side) or at most $y_2 \leq d_i + \ell_2 - 1$ (on the arrival side) by (9); extending on both sides requires $x_1 > x_2$ and $y_2 > y_1$ and costs $(x_1 - y_1) - (x_2 - y_2) \leq K_i - (k + 1 - \ell_2) = d_i + \ell_2 - 2$ by (10). Either way, total length is $\leq \ell_1 + \ell_2 - 1 + d_i \leq h + 1 + d_i \leq s + 1 \leq k$, and symmetrically for $R_2$, contradicting $k$-geodecity.

Therefore there are **at most $r(r - 1)$ low-free cross-path routes** (at most one per ordered pair $i \neq j$) and **at most one return per path**.

### Step 4.4. Coboundary isomorphism and suffix-exchange bound
Let $e$ be the number of nonchain arcs, and work in $\mathbb{R}^e$ indexed by nonchain arcs. For each route $\gamma$, let $\mathbf{1}_\gamma \in \mathbb{R}^e$ be its arc-incidence vector, and let $\mathcal{S} := \operatorname{span}\{\mathbf{1}_\gamma : \gamma \text{ a route}\}$.

**Lemma 4.2.** $\dim \mathcal{S} = e - h$.

*Proof.* Every potential $\phi : H \to \mathbb{R}$ (extended by $0$ on $\bigcup_i V(P_i)$) defines a coboundary vector $\delta\phi \in \mathbb{R}^e$ by $(\delta\phi)(u \to v) := \phi(v) - \phi(u)$. Clearly $\langle \delta\phi, \mathbf{1}_\gamma \rangle = 0$ for every route $\gamma$. The linear map $\phi \mapsto \delta\phi$ is injective: if $\delta\phi = 0$, then for every $w \in H$, choosing a prefix from $\bigcup_i V(P_i)$ to $w$ inside $H$ gives $\phi(w) = 0$. Conversely, if $\omega \in \mathcal{S}^\perp$, then for each $w \in H$ fix a suffix $S_w$ from $w$ to $\bigcup_j V(P_j)$ inside $H$; for any prefix $P_w$ from $\bigcup_i V(P_i)$ to $w$, acyclicity of $G[H]$ ensures $P_w \cdot S_w$ is a route, so $\omega(P_w) = -\omega(S_w)$ is independent of $P_w$. Defining $\phi(w) := \omega(P_w)$ (and $0$ on $\bigcup_i V(P_i)$) satisfies $\omega = \delta\phi$ on every nonchain arc $u \to v$ (by appending $u \to v$ to $P_u$ when $u \in H$, or directly when $u \in \bigcup_i V(P_i)$). Hence $\mathcal{S}^\perp = \operatorname{im}(\delta)$ has dimension $h$, so $\dim \mathcal{S} = e - h$. $\square$

Let $\mathcal{U} \subseteq \mathcal{S}$ be the subspace spanned by all low-free cross-path routes and all returns on paths with $d_i > 0$; by Step 4.3,
\[
\dim \mathcal{U} \leq r(r - 1) + |\{i : d_i > 0\}|.
\]
Whenever two routes $\gamma_1, \gamma_2$ share an internal vertex $w \in H$, exchanging their suffixes at $w$ yields two valid routes $\gamma_1', \gamma_2'$ (by acyclicity of $G[H]$) with $\mathbf{1}_{\gamma_1} + \mathbf{1}_{\gamma_2} = \mathbf{1}_{\gamma_1'} + \mathbf{1}_{\gamma_2'}$.

Let $W \subseteq H$ be the set of all high points of returns on paths with $d_i = 0$. Every such return has at least one high point in $W$ (Step 4.2).
1. If two distinct returns $\rho_1, \rho_2$ (with $d_{i_1} = d_{i_2} = 0$) share a high point $w \in W$, then $i_1 \neq i_2$ (at most one return per path). Exchanging suffixes at $w$ produces two cross-path routes whose lengths at $w$ are both $\geq k$, hence low-free (since $L(w) + R(w) \geq 2k$ gives $\max(0, 2k - 1 - L(w) - R(w)) = 0$). Thus $\mathbf{1}_{\rho_1} + \mathbf{1}_{\rho_2} \in \mathcal{U}$, so all $d_i = 0$ returns high at $w$ span at most $1$ dimension in $\mathcal{S}/\mathcal{U}$.
2. Let $\gamma$ be any route having a low point $w \in W$, and pick a $d_i = 0$ return $\rho$ high at $w$. By Step 4.3 (prefix/suffix uniqueness), the path index $i$ of $\rho$ differs from both the start and end path indices of $\gamma$ (otherwise a length $\leq k - 1$ at $w$ would equal a length $\geq k$ at $w$). Exchanging suffixes of $\gamma$ and $\rho$ at $w$ produces two cross-path routes $\gamma_1', \gamma_2'$ such that on each of $\gamma_1', \gamma_2'$, one of $L(w), R(w)$ strictly increases (from $\leq k - 1$ to $\geq k$) while the other is unchanged. By the exact low-point count formula $\max(0, 2k - 1 - L(w) - R(w))$ (which is $\geq 1$ on $\gamma$), both $\gamma_1'$ and $\gamma_2'$ have **strictly fewer** low points than $\gamma$. By induction on the number of low points, $\mathcal{S}/\mathcal{U}$ is spanned by one $d_i = 0$ return per $w \in W$ together with all routes whose low points lie entirely in $H \setminus W$.
3. For each $w \in H \setminus W$, at most one route can have $w$ as a low point: by (P1) and (P2), $w$ determines a unique walk of length $\leq k - 1$ from $A$ to $w$ and a unique walk of length $\leq k - 1$ from $w$ to $B$, which uniquely determine the route's nonchain prefix and suffix.

Thus $\dim(\mathcal{S}/\mathcal{U}) \leq |W| + (h - |W|) = h$, so
\[
e - h = \dim \mathcal{S} = \dim \mathcal{U} + \dim(\mathcal{S}/\mathcal{U}) \leq r(r - 1) + |\{i : d_i > 0\}| + h,
\]
giving $e \leq r(r - 1) + |\{i : d_i > 0\}| + 2h$. Adding the $r(k - 1) + D_*$ chain arcs yields the route-space bound
\[
m = r(k - 1) + D_* + e \leq r(k - 1) + r(r - 1) + D_* + |\{i : d_i > 0\}| + 2h \leq r(k - 1) + r(r - 1) + 2(D_* + h) = f(n, k). \tag{11}
\]
Together with Section 1, this proves $\operatorname{ex}(n; k) = \operatorname{ex}_{\geq 1}(n; k) = f(n, k)$, establishing **Theorem 1(2)**.

### Step 4.5. Equality in (11): automatic strong connectivity and $k \mid n$ uniqueness — Proof of Theorem 1(3)
Suppose $m = f(n, k)$. Then every inequality in (11) holds with equality, forcing simultaneously:
- **(E1)** $|\{i : d_i > 0\}| = D_*$, so $d_i \in \{0, 1\}$ for every $1 \leq i \leq r$;
- **(E2)** $\dim \mathcal{U} = r(r - 1) + |\{i : d_i > 0\}|$, which — because Step 4.3 bounds the number of generating routes of $\mathcal{U}$ by $r(r - 1) + |\{i : d_i > 0\}|$ — forces **every ordered pair $(i, j)$ with $i \neq j$ to admit a low-free route from $P_i$ to $P_j$** (and every $i$ with $d_i = 1$ to admit a return);
- **(E3)** $\dim(\mathcal{S}/\mathcal{U}) = h$.

1. **Uniqueness for $k \mid n$ ($s = 0$):** Here $D_* = h = 0$, so $H = \emptyset$ and every $P_i$ has order $k$. Every nonchain arc is a length-$1$ route, forced by (9) and (10) to be of the form $(i, k - 1) \to (j, 0)$ with $i \neq j$, and (E2) requires all $r(r - 1)$ such arcs. Hence $G \cong G(kr, k)$.
2. **Automatic strong connectivity for every $0 \leq s < k$:** By Section 3 and Observation 4.1, at least $p \geq 2$ of the paths $P_1, \dots, P_r$ are clean chains $Q_1, \dots, Q_p$. For any two distinct clean chains $P_c, P_{c'}$, the forced cross-path routes from (E2) between them must leave from $(c, k - 1)$ and enter at $(c', 0)$ (and symmetrically from $(c', k - 1)$ to $(c, 0)$). Hence all $p$ clean chains lie in a single strongly connected component $S$ of $G$.

   We show that every vertex $u \in V(G)$ reaches $S$:
   - If $u \in H$, follow out-arcs greedily (using $\delta^+ \geq 1$); by acyclicity of $G[H]$, $u$ reaches some path $P_i$. Thus it suffices to check $u \in V(P_i)$ for every non-clean path $P_i$.
   - Walk forward along $P_i$ from $u$ to $(i, K_i)$. Using $\delta^+ \geq 1$ and acyclicity of $G[H]$, extend an out-arc from $(i, K_i)$ through $H$ until its first hit of $\bigcup_j V(P_j)$ at some $(j, y)$, forming a route $R_1$ of length $\ell_1 \geq 1$. If $P_j$ is clean, then $(i, K_i)$ reaches $P_j \subseteq S$. Otherwise, pick any clean chain $P_c$ (so $c \neq j$); by (E2), there is a forced route $R_2$ of length $\ell_2 \geq 1$ from some $(j, x')$ to $(c, 0) \in S$.
     - If $R_1$ and $R_2$ share an internal vertex $w \in H$, then $(i, K_i) \xrightarrow{R_1} w \xrightarrow{R_2} (c, 0) \in S$.
     - If $R_1$ and $R_2$ have disjoint interiors in $H$, then $(\ell_1 - 1) + (\ell_2 - 1) \leq h$. By (9), $y \leq d_j + \ell_1 - 1$ and $x' \geq k - \ell_2$, so
       \[
       x' - y \geq k - \ell_2 - (d_j + \ell_1 - 1) = k - 1 - d_j - (\ell_1 + \ell_2 - 2) \geq k - 1 - d_j - h \geq k - 1 - s \geq 0.
       \]
       Hence $y \leq x'$, so $(i, K_i) \xrightarrow{R_1} (j, y) \xrightarrow{P_j} (j, x') \xrightarrow{R_2} (c, 0) \in S$.

   Now consider the converse $G^{\mathrm{rev}}$. Reversing all arcs swaps $A \leftrightarrow B$, preserves (P1)–(P3), $\delta^+, \delta^- \geq 1$, $k$-geodecity, size $f(n, k)$, the minimum-total-length paths $P_1^{\mathrm{rev}}, \dots, P_r^{\mathrm{rev}}$ (including the same $p \geq 2$ clean chains in $S$), and the remainder $H$. Applying the exact same argument to $G^{\mathrm{rev}}$ shows that every vertex $v \in V(G)$ reaches $S$ in $G^{\mathrm{rev}}$, i.e., $S$ reaches every $v \in V(G)$ in $G$. Therefore $G$ is strongly connected.

This completes the proof of **Theorem 1**. $\square$

---

## 5. Proof of Theorem 2: Exact Classification for $n = kr + 1$

Let $k \geq 2$ and $n = kr + 1 \geq N(k) = 10^5 k^{23}$ (in particular $r \geq 10^5 k^{22} \geq 4$). Let $G$ be a $k$-geodetic digraph of order $n$ with $\delta^+(G), \delta^-(G) \geq 1$ and size $m = f(kr + 1, k) = r^2 + (k - 2)r + 2$. By Sections 3–4, $G$ admits $r$-sets $A, B$ satisfying (P1)–(P3) and minimum-total-length disjoint $A$-to-$B$ paths $P_1, \dots, P_r$ with acyclic remainder $H$ satisfying $D_* + h = s = 1$. Since $D_* = \sum_{i=1}^r d_i$ and $h = |H|$ are non-negative integers, $D_* + h = 1$ exhausts all possibilities into exactly two cases: $(D_*, h) = (1, 0)$ (Case 1) or $(D_*, h) = (0, 1)$ (Case 2).

### Step 5.1. Necessity (Exhaustive classification of Case 1 and Case 2)

**Case 1: $D_* = 1$ and $h = 0$.**
Here $H = \emptyset$. Relabel so that $d_1 = 1$ ($P_1$ has positions $0, \dots, k$) and $d_i = 0$ for $2 \leq i \leq r$ ($P_i$ has positions $0, \dots, k - 1$). Every nonchain arc is a length-$1$ route, and there are $e = r(r - 1) + 1$ nonchain arcs. By (9), every nonchain arc from $P_i$ to $P_j$ leaves from $x \geq k - 1$ (so $x = k - 1$ for $i \geq 2$, $x \in \{k - 1, k\}$ for $i = 1$) and arrives at $y \leq d_j$ (so $y = 0$ for $j \geq 2$, $y \in \{0, 1\}$ for $j = 1$). By (10), the only possible return is $(1, k) \to (1, 0)$. By Step 4.3, there is at most one nonchain arc for each ordered pair $(i, j)$ with $i \neq j$. Since $e = r(r - 1) + 1$, the return $(1, k) \to (1, 0)$ must be present and every ordered pair $i \neq j$ has exactly one nonchain arc from $P_i$ to $P_j$:
- for all $2 \leq i, j \leq r$ with $i \neq j$: $(i, k - 1) \to (j, 0)$;
- define $S_{\mathrm{out}} := \{j \in \{2, \dots, r\} : (1, k - 1) \to (j, 0)\}$ (the remaining $j \geq 2$ receive from $(1, k)$);
- define $S_{\mathrm{in}} := \{i \in \{2, \dots, r\} : (i, k - 1) \to (1, 1)\}$ (the remaining $i \geq 2$ send to $(1, 0)$).

If there existed distinct indices $i \in S_{\mathrm{in}}$ and $j \in S_{\mathrm{out}}$ ($i \neq j$), then the walk
\[
(i, k - 1) \to (1, 1) \xrightarrow{\text{chain segment of length } k - 2 \text{ on } P_1} (1, k - 1) \to (j, 0)
\]
(where the chain segment on $P_1$ from $(1, 1)$ to $(1, k - 1)$ is trivial when $k = 2$) would have length $1 + (k - 2) + 1 = k$ and collide with the direct arc $(i, k - 1) \to (j, 0)$ of length $1$, violating $k$-geodecity. Hence $S_{\mathrm{in}} \times S_{\mathrm{out}} \subseteq \{(i, i) : 2 \leq i \leq r\}$, leaving exactly three pairwise disjoint possibilities:
1. $S_{\mathrm{in}} = \emptyset$ and $|S_{\mathrm{out}}| = t \in \{0, 1, \dots, r - 1\}$ (counting the double-empty case $S_{\mathrm{in}} = S_{\mathrm{out}} = \emptyset$ once as $t = 0$): relabeling $\{2, \dots, r\}$ yields $B_{k;r,t}$.
2. $S_{\mathrm{out}} = \emptyset$ and $S_{\mathrm{in}} \neq \emptyset$, with $|S_{\mathrm{in}}| = t \in \{1, \dots, r - 1\}$: relabeling $\{2, \dots, r\}$ yields $B'_{k;r,t}$ (noting $B'_{k;r,r-1} \cong B_{k;r,r-1}$, verified in Step 5.3).
3. $S_{\mathrm{in}} = S_{\mathrm{out}} = \{i^*\}$ for a single $i^* \in \{2, \dots, r\}$: relabeling $i^* \mapsto 2$ yields $C_{k;r}$.

**Case 2: $D_* = 0$ and $h = 1$.**
Here $H = \{w\}$, every $P_i$ has order $k$ ($d_i = 0$, positions $0, \dots, k - 1$), and $e = r(r - 1) + 2$. Because $\delta^+, \delta^- \geq 1$ and $G$ has no loops, $a := d^-(w) \geq 1$ and $b := d^+(w) \geq 1$. Every direct nonchain arc ($\ell = 1$) must be of the form $(i, k - 1) \to (j, 0)$ with $i \neq j$ by (9)–(10); let $E_{\mathrm{dir}}$ be the set of direct nonchain arcs, so $|E_{\mathrm{dir}}| = r(r - 1) + 2 - (a + b)$.

Every arc into $w$ extends to a length-$2$ route and every arc out of $w$ ends a length-$2$ route. By (9) with $\ell = 2$, every in-arc of $w$ leaves from position $k - 1$ or $k - 2$, and every out-arc of $w$ enters at position $0$ or $1$. By Step 4.3 (prefix/suffix uniqueness at $w$), each $P_i$ sends at most one arc to $w$ and receives at most one arc from $w$. Partition the indices accordingly:
\[
A_0 := \{i : (i, k - 1) \to w\}, \quad A_1 := \{i : (i, k - 2) \to w\}, \quad
B_0 := \{j : w \to (j, 0)\}, \quad B_1 := \{j : w \to (j, 1)\},
\]
with $a_0 := |A_0|$, $a_1 := |A_1|$, $b_0 := |B_0|$, $b_1 := |B_1|$, $a = a_0 + a_1 \geq 1$, $b = b_0 + b_1 \geq 1$, and $c := |A_0 \cap B_0| \leq \min(a_0, b_0)$.

- For each $i \in A_1$, $(i, 0) \to \dots \to (i, k - 2) \to w$ is a walk of length $k - 1$ from $A$ to $w$, so (P1) forces $a_1 \leq 1$. Dually, (P2) forces $b_1 \leq 1$.
- By (10) for returns of length $\ell = 2$ ($x - y \geq k - 1$), no index $i$ can belong to $A_1 \cap (B_0 \cup B_1)$ or $(A_0 \cup A_1) \cap B_1$; hence $A_1$ is disjoint from $B_0 \cup B_1$, and $B_1$ is disjoint from $A_0 \cup A_1$.

Now count forbidden off-diagonal direct arcs $(i, k - 1) \to (j, 0)$ ($i \neq j$):
1. For $(i, j) \in A_0 \times B_0$ ($i \neq j$): $(i, k - 1) \to w \to (j, 0)$ (len $2$) collides with $(i, k - 1) \to (j, 0)$ (len $1$).
2. For $(i, j) \in A_0 \times B_1$: $(i, k - 1) \to w \to (j, 1)$ (len $2$) collides with $(i, k - 1) \to (j, 0) \to (j, 1)$ (len $2$).
3. For $(i, j) \in A_1 \times B_0$: $(i, k - 2) \to w \to (j, 0)$ (len $2$) collides with $(i, k - 2) \to (i, k - 1) \to (j, 0)$ (len $2$).
4. For $(i, j) \in A_1 \times B_1$: $(i, k - 2) \to w \to (j, 1)$ (len $2$) collides with $(i, k - 2) \to (i, k - 1) \to (j, 0) \to (j, 1)$ (len $3$) **whenever $k \geq 3$** (whereas at $k = 2$, length $3 > 2$ does not collide).
5. For $(j, i) \in A_0 \times A_1$: $(j, k - 1) \to (i, 0) \to \dots \to (i, k - 2) \to w$ (len $k$) collides with $(j, k - 1) \to w$ (len $1$).
6. For $(j, i) \in B_1 \times B_0$: $w \to (j, 1) \to \dots \to (j, k - 1) \to (i, 0)$ (len $k$) collides with $w \to (i, 0)$ (len $1$).

Because $A_1 \cap (B_0 \cup B_1) = \emptyset$, $B_1 \cap (A_0 \cup A_1) = \emptyset$, and $A_0 \cap A_1 = B_0 \cap B_1 = \emptyset$, the pair sets in (1)–(4), (5), and (6) are **pairwise disjoint** subsets of off-diagonal pairs. Thus the number $F$ of missing off-diagonal direct arcs satisfies
\[
F \geq (a b - c - \mathbf{1}_{k=2} a_1 b_1) + a_0 a_1 + b_0 b_1,
\]
and equality $e = r(r - 1) + 2$ requires $a + b - F = 2$, hence
\[
\Delta_2 := a + b - a b + c + \mathbf{1}_{k=2} a_1 b_1 - a_0 a_1 - b_0 b_1 \geq 2.
\]
We evaluate $\Delta_2$ for all four pairs $(a_1, b_1) \in \{0, 1\}^2$:
- **$(a_1, b_1) = (0, 0)$:** $a = a_0 \geq 1$, $b = b_0 \geq 1$, $c \leq \min(a_0, b_0)$, and $\Delta_2 = a_0 + b_0 - a_0 b_0 + c$. Assuming without loss of generality $a_0 \leq b_0$ (so $c \leq a_0$),
  \[
  \Delta_2 \leq 2a_0 + b_0 - a_0 b_0 = 2 - (a_0 - 1)(b_0 - 2) \leq 2,
  \]
  with equality iff $c = a_0$ and either $a_0 = 1$ or $b_0 = 2$ (and $F$ equals the exact lower bound, so all non-forbidden off-diagonal direct arcs are present).
  - If $a_0 = c = 1$ and $b_0 \in \{1, \dots, r\}$: $A_0 = \{i\} \subseteq B_0$. Appending $w$ to the end of $P_i$ produces a chain of order $k + 1$ with return $w \to (i, 0)$, giving $B_{k;r,r-b_0}$ (already in Case 1).
  - Symmetrically, $b_0 = c = 1$ and $a_0 \in \{1, \dots, r\}$ gives $B'_{k;r,r-a_0}$ (already in Case 1, noting $B'_{k;r,0} \cong B_{k;r,0}$ and $B'_{k;r,r-1} \cong B_{k;r,r-1}$).
  - If $a_0 = b_0 = c = 2$: $A_0 = B_0 = \{i_1, i_2\}$, and every off-diagonal direct arc outside $\{i_1, i_2\}^2$ is present. Relabeling $\{i_1, i_2\} \mapsto \{1, 2\}$ yields $D_{k;r}$.
- **$(a_1, b_1) = (1, 0)$:** $a = a_0 + 1$, $b = b_0 \geq 1$, $c \leq \min(a_0, b_0) \leq a_0 b_0$, so
  \[
  \Delta_2 = (a_0 + 1) + b_0 - (a_0 + 1) b_0 + c - a_0 = 1 - a_0 b_0 + c \leq 1 < 2,
  \]
  impossible for all $k \geq 2$.
- **$(a_1, b_1) = (0, 1)$:** By symmetry, $\Delta_2 = 1 - a_0 b_0 + c \leq 1 < 2$, impossible for all $k \geq 2$.
- **$(a_1, b_1) = (1, 1)$:** $a = a_0 + 1$, $b = b_0 + 1$, $c \leq \min(a_0, b_0)$, and
  \[
  \Delta_2 = 1 + \mathbf{1}_{k=2} - a_0 b_0 + c - a_0 - b_0 = 1 + \mathbf{1}_{k=2} - a_0 b_0 - (a_0 - c) - b_0.
  \]
  - For **$k \geq 3$**: $\Delta_2 \leq 1 < 2$, impossible!
  - For **$k = 2$**: $\Delta_2 = 2 - a_0 b_0 - (a_0 - c) - b_0 \leq 2$, with equality iff $a_0 = b_0 = c = 0$ and all $r(r - 1)$ off-diagonal direct arcs are present. Relabeling $A_1 = \{1\}$ and $B_1 = \{2\}$ yields $A_{2;r}$.

### Step 5.2. Sufficiency ($k$-geodecity and strong connectivity of all listed digraphs)
Fix $k \geq 2$ and $r \geq 3$. Each listed digraph clearly has order $kr + 1$, size $r^2 + (k - 2)r + 2$, and is strongly connected (in $B_{k;r,t}$ and $C_{k;r}$, $P_1$ is a $(k+1)$-cycle reaching and reached by every $P_i$ ($i \geq 2$); in $D_{k;r}$, $P_1, P_2$ reach each other via $w$ and communicate directly with $P_3, \dots, P_r$; in $A_{2;r}$, $G(2r, 2)$ is strongly connected and $u_{1,0} \to w \to u_{2,1}$ attaches $w$).

1. **$B_{k;r,t}$ ($0 \leq t \leq r - 1$) and $B'_{k;r,t}$:** First treat the forward digraph $B_{k;r,t}$. Let $E_{\mathrm{jump}}$ be the set of nonchain arcs. Every arc of $E_{\mathrm{jump}}$ enters some chain start $u_{j,0}$, and every vertex on $P_j$ emitting an arc of $E_{\mathrm{jump}}$ lies at position at least $k - 1$ (specifically position $k - 1$ on $P_j$ for $j \geq 2$, and position $k - 1$ or $k$ on $P_1$), at distance at least $k - 1$ from $u_{j,0}$. Thus any walk of length $\leq k$ uses at most one arc of $E_{\mathrm{jump}}$. For each ordered pair $(i, j)$ (including $i = j$), there is at most one arc of $E_{\mathrm{jump}}$ from $P_i$ to $P_j$ (and only $u_{1,k} \to u_{1,0}$ when $i = j$). A $0$-jump walk and a $1$-jump walk cannot share endpoints $u = u_{1,a}, v = u_{1,b}$ ($a \leq b$), because the $1$-jump walk through $u_{1,k} \to u_{1,0}$ has length $(k - a) + 1 + b \geq k + 1$. Two $0$-jump walks coincide on their chain; two $1$-jump walks use the unique jump from $P_i$ to $P_j$ and coincide on prefix and suffix. Hence $B_{k;r,t}$ is $k$-geodetic. Since $k$-geodecity is preserved under arc reversal, every converse $B'_{k;r,t} = (B_{k;r,t})^{\mathrm{rev}}$ is also $k$-geodetic.
2. **$C_{k;r}$:** Again let $E_{\mathrm{jump}}$ be all nonchain arcs. After entering any chain via an arc $e_1 \in E_{\mathrm{jump}}$ other than $u_{2,k-1} \to u_{1,1}$, the head is a chain start $u_{j,0}$, from which every emitter on $P_j$ is at distance $\geq k - 1$, so no second jump can occur within total length $k$. After $e_1 = (u_{2,k-1} \to u_{1,1})$, the only emitter on $P_1$ within distance $k - 2$ is $u_{1,k-1}$ (at distance $k - 2$, zero when $k = 2$), which emits only one jump $e_2 = (u_{1,k-1} \to u_{2,0})$. Therefore the **only** walk of length $\leq k$ using $\geq 2$ arcs of $E_{\mathrm{jump}}$ is
   \[
   W^* := \bigl(u_{2,k-1} \to u_{1,1} \xrightarrow{\text{chain segment of length } k - 2 \text{ on } P_1} u_{1,k-1} \to u_{2,0}\bigr)
   \]
   of length $k$ from $u_{2,k-1}$ to $u_{2,0}$ (with trivial middle segment when $k = 2$). No $0$-jump walk runs from $u_{2,k-1}$ to $u_{2,0}$ (wrong direction on $P_2$), and no $1$-jump walk runs from $P_2$ to $P_2$ (no return on $P_2$). All remaining walks of length $\leq k$ use $\leq 1$ jump, and uniqueness follows identically to $B_{k;r,t}$.
3. **$D_{k;r}$:** Define a *transition* to be either a direct nonchain arc $u_{i,k-1} \to u_{j,0}$ (length $1$, $i \neq j$, $\{i, j\} \neq \{1, 2\}$) or a length-$2$ path $u_{i,k-1} \to w \to u_{j,0}$ ($i, j \in \{1, 2\}$). Every transition leaves an end $u_{i,k-1}$ and enters a start $u_{j,0}$, so any walk of length $\leq k$ contains at most one transition. Every ordered pair $(i, j)$ ($i \neq j$) has exactly one transition; for $i = j$, only $i \in \{1, 2\}$ has a transition (length $2$). Walks of length $\leq k$ starting at $w$ consist of the trivial walk $(w)$ (length $0$) together with the positive-length walks entering $u_{1,0}$ or $u_{2,0}$ and remaining on $P_1$ or $P_2$ without leaving, all ending at pairwise distinct vertices; symmetrically, walks of length $\leq k$ ending at $w$ (including the trivial walk $(w)$) all start at pairwise distinct vertices. Between $u = u_{i,a} \in V(P_i)$ and $v = u_{j,b} \in V(P_j)$, a $0$-transition walk exists only when $i = j$ and $a \leq b$; in that case it cannot compete with a $1$-transition return on $P_i$ ($i \in \{1, 2\}$), because $a \leq b$ gives return length $(k - 1 - a) + 2 + b = k + 1 + (b - a) \geq k + 1$. Any two $1$-transition walks from $u$ to $v$ use the unique transition from $P_i$ to $P_j$ and coincide on prefix and suffix. Thus $D_{k;r}$ is $k$-geodetic.
4. **$A_{2;r}$ ($k = 2$):** Walks of length $\leq 2$ avoiding $w$ lie in $G(2r, 2)$, which is $2$-geodetic. Walks of length $\leq 2$ starting at $w$ are the trivial walk $(w)$ (length $0$), $w \to u_{2,1}$ (length $1$), and $w \to u_{2,1} \to u_{j,0}$ ($j \neq 2$, length $2$), all ending at pairwise distinct vertices; symmetrically, walks of length $\leq 2$ ending at $w$ are $(w)$, $u_{1,0} \to w$, and $u_{i,1} \to u_{1,0} \to w$ ($i \neq 1$), all starting at pairwise distinct vertices. The only length-$\leq 2$ walk with $w$ as an internal vertex is $u_{1,0} \to w \to u_{2,1}$ (length $2$), whereas in $G(2r, 2)$ the unique shortest walk from $u_{1,0}$ to $u_{2,1}$ is $u_{1,0} \to u_{1,1} \to u_{2,0} \to u_{2,1}$ of length $3 > 2$. Thus $A_{2;r}$ is $2$-geodetic.

### Step 5.3. Self-converseness and pairwise non-isomorphism ($r \geq 4$)
First, explicit isomorphisms establish self-converseness of $B_{k;r,0}, B_{k;r,r-1}, C_{k;r}, D_{k;r}, A_{2;r}$:
- $B_{k;r,0}$ and $C_{k;r}$: $u_{1,j} \mapsto u_{1,k-j}$ ($0 \leq j \leq k$) and $u_{i,j} \mapsto u_{i,k-1-j}$ ($i \geq 2$).
- $B_{k;r,r-1}$: $u_{1,j} \mapsto u_{1,k-1-j}$ ($0 \leq j \leq k - 1$), $u_{1,k} \mapsto u_{1,k}$, and $u_{i,j} \mapsto u_{i,k-1-j}$ ($i \geq 2$).
- $D_{k;r}$: $w \mapsto w$ and $u_{i,j} \mapsto u_{i,k-1-j}$ ($1 \leq i \leq r$).
- $A_{2;r}$: $w \mapsto w$, swap $u_{1,0} \leftrightarrow u_{2,1}$ and $u_{1,1} \leftrightarrow u_{2,0}$, and swap $u_{i,0} \leftrightarrow u_{i,1}$ ($i \geq 3$).

Second, for $r \geq 4$ (so $r - 1 \geq 3 > 2$), compute the in/out-degree pair $(d^-(v), d^+(v))$ invariants:
1. **$B_{k;r,0}$ and $B_{k;r,r-1}$** are the only digraphs in the list possessing *both* a vertex of in-degree $r$ and a vertex of out-degree $r$ (each has one $(r, 1)$ and one $(1, r)$ vertex). In $B_{k;r,0}$, the unique $(1, r)$ vertex $u_{1,k}$ has a direct arc to the unique $(r, 1)$ vertex $u_{1,0}$; in $B_{k;r,r-1}$, the unique $(1, r)$ vertex $u_{1,k-1}$ has distance $2$ (no direct arc) to $u_{1,0}$. Thus $B_{k;r,0} \not\cong B_{k;r,r-1}$.
2. **$B_{k;r,t}$ ($1 \leq t \leq r - 2$)** are the only digraphs possessing a vertex of in-degree $r$ ($u_{1,0}$) and *no* vertex of out-degree $r$ (since $t + 1 \leq r - 1$ and $r - t \leq r - 1$). Every vertex $v$ with $d^+(v) \geq 2$ except $u_{1,k}$ has its unique in-neighbour of out-degree $1$ (namely $u_{i,k-2}$ for $i \geq 2$ and $u_{1,k-2}$ for $u_{1,k-1}$), whereas $u_{1,k}$ has $d^+(u_{1,k}) = r - t \geq 2$ and its unique in-neighbour $u_{1,k-1}$ has $d^+(u_{1,k-1}) = t + 1 \geq 2$. Thus $u_{1,k}$ is canonically identified, and its out-degree $r - t \in \{2, \dots, r - 1\}$ separates all $B_{k;r,1}, \dots, B_{k;r,r-2}$.
3. **$B'_{k;r,t}$ ($1 \leq t \leq r - 2$)** are the only digraphs possessing a vertex of out-degree $r$ and *no* vertex of in-degree $r$; they are pairwise non-isomorphic as the converses of $B_{k;r,t}$.
4. **$C_{k;r}$, $D_{k;r}$ (and $A_{2;r}$ at $k = 2$)** have maximum in-degree and maximum out-degree equal to $r - 1$:
   - For $k \geq 3$: $D_{k;r}$ has a unique $(2, 2)$ vertex ($w$), whereas $C_{k;r}$ has no $(2, 2)$ vertex (instead having one $(2, 1)$ vertex $u_{1,1}$ and one $(1, 2)$ vertex $u_{1,k-1}$). Thus $C_{k;r} \not\cong D_{k;r}$.
   - For $k = 2$: $A_{2;r}$ has a $(r - 1, 2)$ vertex ($u_{1,0}$) and a $(2, r - 1)$ vertex ($u_{2,1}$), neither of which occurs in $C_{2;r}$ or $D_{2;r}$ (since $r - 1 \geq 3 > 2$). Both $C_{2;r}$ and $D_{2;r}$ have a unique $(2, 2)$ vertex ($u_{1,1}$ in $C_{2;r}$ and $w$ in $D_{2;r}$); in $D_{2;r}$ both of its in-neighbours have bidegree $(1, r - 1)$, whereas in $C_{2;r}$ its in-neighbours are $u_{1,0}$ of bidegree $(r - 1, 1)$ and $u_{2,1}$ of bidegree $(1, r - 1)$. Hence $C_{2;r}, D_{2;r}, A_{2;r}$ are pairwise non-isomorphic.

Counting gives $2 + 2(r - 2) + 2 = 2r$ pairwise non-isomorphic extremal digraphs for every $k \geq 3$, and $2r + 1$ for $k = 2$. By Theorem 1(3), every $k$-geodetic digraph of order $n = kr + 1 \geq N(k)$ with $\delta^+(G), \delta^-(G) \geq 1$ and size $f(kr + 1, k)$ is strongly connected (and conversely every strongly connected digraph of order $n \geq 2$ has $\delta^+, \delta^- \geq 1$), so the two extremal classifications coincide. This proves **Theorem 2**. $\square$

---

## 6. Proof of Theorem 3: Non-Uniqueness at $n = 3k$ for Every $k \geq 3$

Fix any integer $k \geq 3$, and consider the digraph $H_k$ defined in Section 2 of `target.md`.

1. **Order and size:** $H_k$ has $6$ hub vertices $\{a_0, a_1, a_2, b_0, b_1, b_2\}$ and $3(k - 2)$ internal path vertices, giving order $n = 6 + 3(k - 2) = 3k$. Its arc set consists of $6$ hub arcs and $3(k - 1)$ path arcs, giving size
   \[
   m = 3k + 3 = 3^2 + (k - 2)\cdot 3 = \frac{(3k)^2}{k^2} + \frac{(k - 2)(3k)}{k} = |E(G(3k, k))|.
   \]
2. **Hamiltonicity and strong connectivity:** The directed cycle
   \[
   a_0 \to b_1 \to p_{1,1} \to \dots \to p_{1,k-2} \to a_2 \to a_1 \to b_0 \to p_{0,1} \to \dots \to p_{0,k-2} \to b_2 \to p_{2,1} \to \dots \to p_{2,k-2} \to a_0
   \]
   visits every vertex of $H_k$ exactly once (length $1 + (k - 1) + 1 + 1 + (k - 1) + (k - 1) = 3k$). Hence $H_k$ is Hamiltonian and strongly connected.
3. **$k$-geodecity:** Let $S := \{a_0, a_1, a_2\}$ be the set of branching vertices of $H_k$; every vertex in $S$ has out-degree $2$, while every vertex outside $S$ has out-degree $1$, and $H_k - S$ is an acyclic forest of directed paths (since $b_0 \leadsto b_2 \leadsto p_{2,k-2}$ and $b_1 \leadsto p_{1,k-2}$ contain no directed cycles). Suppose for contradiction that $H_k$ has two distinct walks $W_1, W_2$ of length $\leq k$ with the same endpoints $(u, v)$:
   - If neither walk is a proper prefix of the other, let $z$ be the last vertex of their longest common prefix. Then the next arcs of $W_1$ and $W_2$ out of $z$ differ, so $d^+(z) \geq 2$, hence $z \in S$, and the suffixes of $W_1, W_2$ from $z$ are two distinct walks of length $\leq k$ from $z \in S$ to $v$.
   - If one walk is a proper prefix of the other (say $W_1$ of $W_2$), then the remaining suffix of $W_2$ after $W_1$ is a closed directed walk $C$ of length $1 \leq \ell \leq k$ from $v$ to $v$. Because $H_k - S$ is acyclic, $C$ must visit at least one branching vertex $z \in S$; rotating $C$ to begin and end at $z$ produces a closed walk of length $\ell \in \{1, \dots, k\}$ from $z$ to $z$, distinct from the trivial length-$0$ walk $(z)$ at $z \in S$.

   Thus $H_k$ is $k$-geodetic if and only if for each $z \in \{a_0, a_1, a_2\}$, all directed walks of length $0 \leq \ell \leq k$ starting at $z$ end at pairwise distinct vertices:
   - **From $a_0$:** depth $0$ is $\{a_0\}$; branch $a_0 \to b_0$ visits $b_0, p_{0,1}, \dots, p_{0,k-2}, b_2$ (depths $1, \dots, k$); branch $a_0 \to b_1$ visits $b_1, p_{1,1}, \dots, p_{1,k-2}, a_2$ (depths $1, \dots, k$). All $2k + 1$ vertices are pairwise distinct.
   - **From $a_1$:** identical to $a_0$ with $a_1$ at depth $0$, visiting $2k + 1$ pairwise distinct vertices.
   - **From $a_2$:** depth $0$ is $\{a_2\}$; branch $a_2 \to b_2$ visits $b_2, p_{2,1}, \dots, p_{2,k-2}, a_0$ (depths $1, \dots, k$, $k$ vertices); branch $a_2 \to a_1$ (depth $1$) splits into $b_0, p_{0,1}, \dots, p_{0,k-2}$ (depths $2, \dots, k$, stopping one step before $b_2$; $k - 1$ vertices) and $b_1, p_{1,1}, \dots, p_{1,k-2}$ (depths $2, \dots, k$, stopping one step before $a_2$; $k - 1$ vertices). Together these are $1 + k + 1 + (k - 1) + (k - 1) = 3k$ pairwise distinct vertices (every vertex of $H_k$ exactly once).

   Hence $H_k$ is $k$-geodetic for every $k \geq 3$.
4. **Undirected non-isomorphism:** Since $k \geq 3$, each of the three paths has $k - 2 \geq 1$ internal vertices, all of total degree $d^-(v) + d^+(v) = 2$. In both $\overline{H_k}$ and $\overline{G(3k, k)}$, there are exactly six vertices of total degree $3$:
   - In $\overline{G(3k, k)}$, these six vertices are $\{u_{i,0}, u_{i,k-1} : 1 \leq i \leq 3\}$; because $k \geq 3$, $u_{i,0}$ and $u_{i,k-1}$ are non-adjacent, so the subgraph they induce is $K_{3,3}$ minus a perfect matching, i.e. the $6$-cycle $C_6$, which contains **no $4$-cycle**.
   - In $\overline{H_k}$, these six vertices are $\{a_0, a_1, a_2, b_0, b_1, b_2\}$, whose induced subgraph contains the **$4$-cycle** $a_0 - b_0 - a_1 - b_1 - a_0$.

   Therefore $\overline{H_k} \not\cong \overline{G(3k, k)}$, and hence $H_k \not\cong G(3k, k)$.

In particular, for the four $n = 3k$ entries $(k, n) \in \{(3, 9), (4, 12), (5, 15), (6, 18)\}$ of Table 1 in Section 2 of Tuite, Erskine, and Salia (arXiv:2102.04957v2, pp. 5–6), $H_k$ directly refutes the remark that $\overline{G(n, k)}$ is the unique undirected graph of size $\frac{n^2}{k^2} + \frac{(k-2)n}{k}$ admitting a strongly connected $k$-geodetic orientation. Extending the construction to every integer $k \geq 3$, either $\operatorname{ex}(3k; k) = 3k + 3$ (in which case $H_k$ is a second, non-isomorphic extremal digraph of order $3k$) or $\operatorname{ex}(3k; k) > 3k + 3$ (in which case $G(3k, k)$ is not extremal at all); in either event, without presuming optimality at $n = 3k$, $G(3k, k)$ is not the unique extremal strongly connected $k$-geodetic digraph of order $3k$, forcing any eventual uniqueness threshold in Conjecture 10 to satisfy $N_{\mathrm{uniq}}(k) > 3k$. $\square$
