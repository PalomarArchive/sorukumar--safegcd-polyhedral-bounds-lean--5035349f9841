# Polyhedral Extremal-Norm Bounds for Constant-Time and Reversible Modular Inversion

**Author:** Saurabh Kumar (ORCID: 0009-0004-7944-3492)  
**Lean 4 Formalization:** `safegcd-polyhedral-bounds-lean` (Lean `v4.35.0` + Mathlib)

---

## Abstract

Constant-time modular inversion in elliptic-curve cryptography (such as Bitcoin's `secp256k1` and NIST `P-521`) and reversible modular inversion in quantum elliptic-curve discrete-logarithm circuits both depend on **unconditional worst-case iteration bounds**: because early termination leaks secret scalars in classical side-channel-resistant software and violates fixed circuit depth in quantum architectures, every implementation must execute a statically certified upper bound on the step count.

We unify four such worst-case analyses under a single geometric paradigm—**polyhedral extremal norms and antinorms for switched $2 \times 2$ integer linear systems**—and deliver a complete Lean 4 (`v4.35.0` + Mathlib) formalization proving ten theorems across four algorithms:

1. **Return-Cycle Spectral Radius and Universal All-$M$ Bounds for Standard `divsteps` (Theorems 1–4):** Standard Bernstein–Yang (2019) `divsteps` carries a classic universal bound of $\lfloor 49b/34 \rfloor$ (Theorem 11.2, where $b = \log_2(f^2 + 4g^2)$, yielding `741` steps for $0 \le g \le f \le 2^{256}$ and `1505` for $2^{521}$). Bernstein–Yang (§F.1) identified a 14-step return cycle at $\delta = 1$ with spectral radius $\alpha_{\mathrm{div}}^{14} = (561 + \sqrt{249185})/2^{15}$ ($\alpha_{\mathrm{div}} \approx 2^{-1/2.828340}$), and Wuille (`sipa/safegcd-bounds` README) noted that it was unknown whether $\alpha_{\mathrm{div}}$ is the largest $N$-th root of the spectral radius over $N$-step return cycles. We construct the exact centrally symmetric invariant polytope pair $(H_1, H_0)$ with $22$ and $24$ vertices over $\mathbb{Z}[r]/(r^{28} - 561 r^{14} + 16384)$ ($r = 1/\alpha_{\mathrm{div}}$), verify all seven reduced transition inclusions (`E`, `A`, `Tp`, `Tm`, `S`, `ESE`, `ASE`) purely in the Lean kernel, and prove (together with our formalization of the BY19 §F.1 14-cycle) that **the maximal per-step spectral radius over $\delta = 1$ return cycles of the linear relaxation `divstepWord` equals $\alpha_{\mathrm{div}}$**. Combined with the parity invariant $\delta_k \equiv k + 1 \pmod 2$ (which forbids $\delta_k = 0$ at even $k$), we obtain a machine-checked Lean 4 universal all-$M$ bound improving BY19: **`725` steps for odd $f$ and $0 \le g \le f \le 2^{256}$** (`-16` vs. BY19's universal `741`, though `1` step above Russell O'Connor's 256-bit-specific Coq bound `724`) and **`1474` steps for odd $f$ and $0 \le g \le f \le 2^{521}$** (`-31` vs. BY19's `1505`, matching Wuille's empirical `1474`).
2. **Machine-Checked Universal All-$M$ Proof for `hddivsteps` (Theorems 5–6):** Formalizing Wuille's half-delta `hddivsteps` all-$M$ invariant-hull framework (`sipa/safegcd-bounds`, `genproofhd.md`) across all $M \ge 1$—extending beyond Russell O'Connor's 256-bit-only Coq proof (`590` steps) to all $M \ge 1$—we construct a compact 52-vertex exact-integer outer polytope pair $(H_{1/2}, H_{-1/2})$ at rational contraction rate $\alpha_{\mathrm{hd}} = 3701/5000 = 0.7402$ ($2.30408$ steps/bit, within $0.024\%$ of the 54-cycle algebraic rate). All eight reduced transition inclusions verify in pure integer arithmetic, reproducing `genproofhd.md`'s exact closed-form numbers: **`591` steps for odd $f$ and $0 \le g \le f \le 2^{256}$** (`1` step above O'Connor's 256-bit Coq bound `590`) and **`1201` steps for odd $f$ and $0 \le g \le f \le 2^{521}$**.
3. **Exact Two-Sided Minimax `2n - 1` Bound for Fused Divide-by-4 `divstep2` (Theorem 7):** We analyze `divstep2`, a fused divide-by-4 variant of the Brent–Kung (1985) Algorithm PM / Bernstein–Yang (2019, §8.6) `pmdivstep` plus-or-minus recurrence (starting at $\delta = 0$: even $g \mapsto g/2$; odd $g \mapsto (g \pm f)/4$, choosing whichever numerator is divisible by $4$ via the bottom two bits of $f$ and $g$). Using the exact squared weighted-box Lyapunov potential $\Phi(\delta, f, g) = \max(2^{-\delta} f^2, 2^\delta g^2)$ together with parity $\delta_k \equiv k \pmod 2$ and the explicit witness family $(2^n - 1, 2^{n-1})$ ($n \ge 2$; $(1, 1)$ for $n = 1$), we prove that the worst-case iteration count over odd $f$ and $0 \le g \le f < 2^n$ is **exactly $2n - 1$ for every $n \ge 1$** with zero gap (**`511` steps**, exact over odd $0 \le g \le f < 2^{256}$ and an upper bound at the fixed `secp256k1` prime; **`1041` steps**, exact over odd $0 \le g \le f < 2^{521}$ and an upper bound at `P-521`).
4. **Formalization and Minimax Tightening of Reversible Quantum EEA (Theorems 8–10):** We formalize the 4-row polyhedral antinorm proof of Luo et al. (`arXiv:2607.13816`, Appendix A.1) in Lean in terms of the binary-quotient bit-weight $W = \mathrm{eeaBitWeight}(p, x) = \sum (\lfloor \log_2 q_i \rfloor + 1)$ (which gives step count $N = 4W$ under the cited four-phase reversible Proos–Zalka Extended Euclidean Algorithm cost model). Stated for all $p, x \in \mathbb{N}$ with $1 \le x$ and $2x < p$ (not only prime $p$), we prove $2 \lambda_{\mathrm{eea}}^W \le \lambda_{\mathrm{eea}}^2 p$ ($\lambda_{\mathrm{eea}} = (2 + \sqrt{3})^{1/3}$), derive $W \le \lceil (3 / \log_2(2 + \sqrt{3})) n \rceil$ for all $n \ge 1$, **tighten the 256-bit quotient-weight bound to $W \le 404$** (implying $N = 4W \le 1616$ under the four-phase cost model, vs. `arXiv:2607.13816`'s $W \le 405$ / $N \le 1620$)—exact minimax over all $2x < p < 2^{256}$, attained by an explicit coprime pair strictly below the `secp256k1` prime $2^{256} - 2^{32} - 977$—establish $W \le 823$ ($N = 4W \le 3292$ under the four-phase cost model) for `P-521`, and prove asymptotic sharpness via the infinite coprime alternating-quotient family.

*AI Assistance Disclosure:* Symbolic polytope certificate generation, Lean 4 formalization, and post-audit remediation were assisted by Gemini 4 Neon (XHigh) (Antigravity CLI), and an independent pre-submission cold audit was conducted using Claude Opus (Claude Code CLI), under the direction and verification of the author; all ten theorems are mechanically verified by the Lean 4 kernel and Comparator.

---

## 1. Unified Framework: Polyhedral Extremal Norms & Antinorms

Each of the four algorithms evolves a pair $(f, g) \in \mathbb{Z}^2$ (or $(r_i, r_{i+1}) \in \mathbb{N}^2$) by state-dependent $2 \times 2$ linear maps:
- For **forward contraction** (`divsteps`, `hddivsteps`, `divstep2`), we construct a family of centrally symmetric compact convex polygons $\{H_\delta\}$ satisfying $M_{\delta \to \delta'}(H_\delta) \subseteq \alpha \cdot H_{\delta'}$ (equivalently $(r M_{\delta \to \delta'})(H_\delta) \subseteq H_{\delta'}$ where $r = 1/\alpha$). Embedding the initial domain $\{0 \le g \le f \le M\}$ into $q \cdot H_{\delta_0}$ bounds $|g_k|$ geometrically by $O(M \alpha^k)$, forcing $g_k = 0$ once the bound falls below $1$.
- For **backward growth** (Proos–Zalka binary-quotient EEA), the Euclidean matrix $M(q) = \begin{pmatrix} q & 1 \\ 1 & 0 \end{pmatrix}$ of weight $d(q) = \lfloor \log_2 q \rfloor + 1$ satisfies a supermultiplicative **polyhedral antinorm** $F(a, b) = \min_{0 \le j \le 3} u_j \cdot (a, b)$ with $F(M(q) v) \ge \lambda^{d(q)} F(v)$ on the cone $0 \le b \le a$, immediately yielding $2 \lambda^W \le \lambda^2 p$.

In Lean 4 (`SafeGCD/Common.lean`), every 2D convex-hull inclusion $q \in \mathrm{conv}(0, a, b) \subseteq \mathrm{conv}(V)$ reduces to three elementary determinant (Cramer) inequalities:
$$\det(a, b) > 0, \qquad \det(q, b) \ge 0, \qquad \det(a, q) \ge 0, \qquad \det(q, b) + \det(a, q) \le \det(a, b).$$
Furthermore, any compact centrally symmetric convex polygon $H$ containing $(\pm \delta_0, 0), (0, \pm \delta_0)$ and contained in $[-R, R]^2$ with $M(H) \subseteq c H$ yields an elementary complex spectral-radius bound $\|\mu\| \le c$ (`spectral_radius_le_of_invariant_hull`) by applying $M^k$ to real and imaginary parts of any complex eigenvector $v \neq 0$ and noting that $(\|\mu\| / c)^k$ cannot diverge.

---

## 2. Pillar 1: Standard `divsteps`, Return-Cycle Spectral Radius, and All-$M$ Bounds

### Definition and Linear Relaxation
Standard Bernstein–Yang `divsteps` iterates $(\delta, f, g) \mapsto$
$$\begin{cases}
(1 - \delta,\, g,\, (g - f)/2) & \text{if } \delta > 0 \land g \text{ odd} \quad (\text{swap } S),\\
(\delta + 1,\, f,\, (g + f)/2) & \text{if } \delta \le 0 \land g \text{ odd} \quad (\text{add } A),\\
(\delta + 1,\, f,\, g/2) & \text{if } g \text{ even} \quad (\text{even } E),
\end{cases}$$
starting from $\delta = 1$. Its nondeterministic real linear relaxation (`divstepWord`) tracks the $\delta$-state and accumulates the $2 \times 2$ real matrix product along any branch word $w \in \{\mathsf{false}, \mathsf{true}\}^*$.

### Exact 22/24-Vertex Algebraic Polytope over $\mathbb{Z}[r]/(r^{28} - 561 r^{14} + 16384)$
Let $\alpha_{\mathrm{div}} = ((561 + \sqrt{249185})/2^{15})^{1/14}$ and $r = 1/\alpha_{\mathrm{div}}$, so $r^{14} = (561 - \sqrt{249185})/2$ satisfies the exact quadratic minimal polynomial in $r^{14}$:
$$r^{28} = 561 r^{14} - 16384.$$
Iterating the rescaled operators $E_r = r E$, $A_r = r A$, $S_r = r S$, and the auxiliary $\delta \ge 2$ / $\delta \le -1$ return operators $T_\pm = \begin{pmatrix} r^2/2 & \pm r^2/8 \\ 0 & r^2/2 \end{pmatrix}$, $E_r S_r E_r$, and $A_r S_r E_r$ starting from the leading eigenvector of the 14-step cycle `ESEESASASESASA` converges in **10 exact symbolic iterations** to a finite fixed-point pair $(H_1, H_0)$ with:
- $|V(H_1)| = 22$ vertices ($11$ antipodal pairs) and $|V(H_0)| = 24$ vertices ($12$ antipodal pairs).
- Uniformly scaled by $8192$, every vertex coordinate is a 1- or 2-term sparse integer polynomial in $\mathbb{Z}[r]$.

We extend $(H_1, H_0)$ to every $\delta \in \mathbb{Z}$ (`divHull`) by
$$H_\delta = \begin{cases}
H_1 & \text{if } \delta = 1,\\
H_0 & \text{if } \delta = 0,\\
E_r^{\delta - 1}(H_1) & \text{if } \delta > 1,\\
(S_r E_r^{-\delta})(H_1) & \text{if } \delta < 0.
\end{cases}$$
Every single-step transition across all $\delta \in \mathbb{Z}$ then reduces cleanly to the seven finite base inclusions (`E(H0) ⊆ H1`, `A(H0) ⊆ H1`, `Tp(H1) ⊆ H1`, `Tm(H1) ⊆ H1`, `S(H1) ⊆ H0`, `ESE(H1) ⊆ H0`, `ASE(H1) ⊆ H0`) in `SafeGCD/DivstepBounds.lean`:
- For $\delta \ge 1$, $E_r(H_\delta) = H_{\delta + 1}$ directly; for $\delta > 1$, $S_r(H_\delta) = S_r E_r^{\delta - 1}(H_1) = H_{1 - \delta}$ tautologically; for $\delta = 1$, $S_r(H_1) \subseteq H_0$.
- For $\delta = 0$, $E_r(H_0) \subseteq H_1$ and $A_r(H_0) \subseteq H_1$.
- For $\delta = -1$, $E_r(H_{-1}) = E_r S_r E_r(H_1) \subseteq H_0$ and $A_r(H_{-1}) = A_r S_r E_r(H_1) \subseteq H_0$.
- For $\delta \le -2$ (writing $m = -\delta \ge 2$), both $E_r(S_r E_r^m)$ and $A_r(S_r E_r^m)$ factor identically as
  $$(S_r E_r^{m-1}) \circ \big(t_\pm T_+ + (1 - t_\pm) T_-\big), \qquad t_\pm = \frac{1 \pm 8/2^{m+1}}{2} \in [0, 1],$$
  which preserves $H_1$ by convexity since $T_+(H_1) \subseteq H_1$ and $T_-(H_1) \subseteq H_1$.

In `SafeGCD/DivstepPolytope.lean`, all 7 base inclusions are verified purely in the Lean kernel (`decide`, zero `native_decide`): boundary vertices match by exact canonical vector equality modulo $r^{28} - 561 r^{14} + 16384$, and strict interior points satisfy 40-bit certified rational interval Cramer inequalities with positive slack.

### Theorems 1–4 (`SafeGCD/DivstepBounds.lean`)
- **Theorem 1 (`divstep_jsr_upper_bound`):** By induction on branch words $w$, `divstepWord_hull_inv` proves $M_w(H_1) \subseteq \alpha_{\mathrm{div}}^{|w|} H_{\delta_{\mathrm{end}}}$. Whenever $\delta_{\mathrm{end}} = 1$, we have $M_w(H_1) \subseteq \alpha_{\mathrm{div}}^{|w|} H_1$ and `spectral_radius_le_of_invariant_hull` yields $\|\mu\| \le \alpha_{\mathrm{div}}^{|w|}$ for every complex eigenvalue $\mu$ of $M_w$. *(Note on scope: non-return words such as $E^k$ stretch $H_{k+1} = E_r^k(H_1)$ horizontally and fix $(1, 0)$, corresponding to the $g = 0$ fixed point; accordingly, Theorem 1 specifically states the spectral-radius bound for $\delta = 1$ return cycles, and no compared theorem claims a uniform operator-norm bound across arbitrary non-return words.)*
- **Theorem 2 (`divstep_jsr_lower_bound`):** Formalizes the 14-step return cycle of Bernstein–Yang (§F.1), `w = ESEESASASESASA` (`[false, true, false, false, true, true, true, true, true, false, true, true, true, true]`), which returns to $\delta = 1$ with exact matrix
  $$M_w = \frac{1}{2^{14}}\begin{pmatrix} 328 & 316 \\ 190 & 233 \end{pmatrix},$$
  whose real eigenvector $v = (316,\, (\sqrt{249185} - 95)/2)^T \neq 0$ has exact eigenvalue $(561 + \sqrt{249185})/2^{15} = \alpha_{\mathrm{div}}^{14}$. Together with Theorem 1, this proves that **the maximal per-step spectral radius over $\delta = 1$ return cycles of the linear relaxation `divstepWord` equals $\alpha_{\mathrm{div}}$**, answering the open question stated in Wuille's `sipa/safegcd-bounds` README.
- **Theorem 3 (`divstep_universal_termination`):** On the scaled hull, $|g| \le G_1 = 1667847$ on $H_1$, $|g| \le G_0 = 1972689$ on $H_0$, and the initial triangle $\mathrm{conv}\{(0,0), (1,0), (1,1)\}$ embeds into $(407/400) G_1^{-1} H_1$. Tracking the integer-$\delta$ termination invariant yields $g_k = 0$ whenever $\frac{G_0}{G_1} \cdot \frac{407}{400} M \alpha_{\mathrm{div}}^k < 1$ (since $1.203474 < 1204/1000$). Moreover, every step flips the parity of $\delta$, so $\delta_k \equiv k + 1 \pmod 2$; when $k$ is **even**, $\delta_k$ is odd and cannot equal $0$, eliminating the $G_0 / G_1$ factor and sharpening the threshold to $\frac{1018}{1000} M \alpha_{\mathrm{div}}^k < 1$ (since $407/400 = 1.0175 < 1.018$). GCD preservation gives $|f_k| = \gcd(f, g)$.
- **Theorem 4 (`divstep_secp256k1_and_p521`):** Using $10467/8192 < r$ and factored Bernoulli inequalities $(1007/1000) \cdot 2^6 < (10467/8192)^{17}$:
  - For odd $f$ and $0 \le g \le f \le M = 2^{256}$, $k = 725 = 42 \cdot 17 + 11$ satisfies $\frac{1204}{1000} \cdot 2^{256} \alpha_{\mathrm{div}}^{725} < 1$ (**`725` steps**, improving Bernstein–Yang's universal $\lfloor 49b/34 \rfloor$ bound `741` by `16` steps, where $b = \log_2(f^2 + 4g^2)$). Note that Russell O'Connor's 256-bit-specific Coq proof (`sipa/safegcd-bounds/tree/master/coq/divsteps/divsteps724_proof.v`) certifies **`724` steps** for odd $f$ with $0 \le g \le f \le \text{0x1030596cf6d817d1357f908ef70cdb00b38d047fbba852139babb6c8646fb15b2} > 2^{256}$ (matching Wuille's empirical formula $\max(2\lfloor(2455\log_2 M + 1402)/1736\rfloor, 2\lfloor(2455\log_2 M + 1676)/1736\rfloor - 1) = 724$ at $2^{256}$, verified computationally for $M \le 2^{6606}$), so our universal all-$M$ instance is `1` step above the 256-bit Coq bound.
  - For odd $f$ and $0 \le g \le f \le M = 2^{521}$, $k = 1474 = 86 \cdot 17 + 12$ is **even** and satisfies $\frac{1018}{1000} \cdot 2^{521} \alpha_{\mathrm{div}}^{1474} < 1$ (**`1474` steps**, saving `31` steps vs. BY19's `1505` and matching Wuille's empirical `1474`).

---

## 3. Pillar 2: Machine-Checked Lean 4 All-$M$ Proof for `hddivsteps`

Wuille's half-delta variant `hddivsteps` starts at rational $\delta = 1/2$, represented equivalently in `Challenge.lean` via integer-scaled $\delta$ starting at $\delta = 1$ with updates $2 - \delta$ (swap) and $\delta + 2$ (non-swap), so $\delta_k$ remains odd for all $k$.

In `sipa/safegcd-bounds/genproofhd.md`, Wuille presented a pen-and-paper all-$M$ proof using an algebraic invariant hull (`P_{1/2}` with 102 vertices and `P_{-1/2}` with 104 vertices over $\mathbb{Q}(\alpha, \sqrt{273548757304312537})$ where $\alpha = ((1591853137 + 3\sqrt{273548757304312537})/2^{55})^{1/54}$), yielding closed forms $\lfloor(45907 \log_2 M + 30179)/19929\rfloor$ (for $0 \le f, g \le M$) and $\lfloor(45907 \log_2 M + 26313)/19929\rfloor$ (for $0 \le g \le f \le M$), both of which evaluate to **`591`** at $M = 2^{256}$ and **`1201`** at $M = 2^{521}$. Separately, Russell O'Connor (`sipa/safegcd-bounds/tree/master/coq/hddivsteps/hddivsteps590_proof.v`, Coq 8.13) machine-checked **`590` steps** specifically for odd $f$ with $0 \le g \le f \le \text{0x101c840faed222b9ef3bfe933011b277f84ee3d3f6dc8b496d8cd75b8315afec2} > 2^{256}$.

To obtain a **machine-checked Lean 4 all-$M$ proof** without carrying a 54th-root algebraic number field in the kernel, we construct a **compact 52-vertex exact-integer outer polytope pair** $(H_{1/2}, H_{-1/2})$ at rational contraction rate $\alpha_{\mathrm{hd}} = 3701/5000 = 0.7402$ ($2.30408$ steps/bit vs. $2.30353$ for the 54-cycle, a $0.024\%$ gap), scaled so $\max |g| = 100000$ on $H_{1/2}$ and embedding the initial triangle with $C_{\mathrm{tri}} \le 1102/1000$.

All eight reduced matrix inclusions (`S`, `Tp`, `Tm`, `E`, `A`, `SE`, `ESE^2`, `ASE^2`) verify via exact integer Cramer determinants in the Lean kernel (`SafeGCD/HDDivstepPolytope.lean`). Extending to every odd integer $\delta$ (`hdHull`) by $H_1 = H_{1/2}$, $H_{-1} = H_{-1/2}$, $H_\delta = E_r^{(\delta-1)/2}(H_{1/2})$ for $\delta > 1$, and $H_\delta = (S_r E_r^{(1-\delta)/2})(H_{1/2})$ for $\delta < -1$ (with the tail factorizations $E_r(S_r E_r^m), A_r(S_r E_r^m) = (S_r E_r^{m-1}) \circ (t_\pm T_+ + (1 - t_\pm) T_-)$ for $m \ge 3$ where $t_\pm = (1 \pm 16/2^{m+1})/2 \in [0, 1]$), and proving the termination invariant yields:
- **Theorem 5 (`hddivstep_universal_termination`):** For all $M \ge 1$, odd $f$, $0 \le g \le f \le M$, and $\frac{1102}{1000} M (3701/5000)^k < 1$, `hddivstep^[k] (1, f, g)` terminates with $g_k = 0$ and $|f_k| = \gcd(f, g)$.
- **Theorem 6 (`hddivstep_secp256k1_and_p521`):** Instantiating via $2^{13} (3701/5000)^{30} < 987/1000$ yields **`591` steps for odd $f$ and $0 \le g \le f \le 2^{256}$** and **`1201` steps for odd $f$ and $0 \le g \le f \le 2^{521}$**—reproducing the exact values of `genproofhd.md`'s all-$M$ closed forms (`591` is `1` step above O'Connor's 256-bit-only Coq bound `590`).

---

## 4. Pillar 3: Exact Minimax `2n - 1` Bound for Fused Divide-by-4 `divstep2`

Brent and Kung (1985, Algorithm PM) introduced the plus-minus binary GCD algorithm choosing $(g \pm f)$ divisible by $4$ from the two least significant bits alongside an integer difference counter $\delta$; Bernstein and Yang (2019, §8.6, *"A plus-or-minus variant"*) formulated the single-shift constant-time version `pmdivstep`, where an odd step chooses $(g \pm f)/2$ guaranteed to be even so the subsequent step divides by $2$ again. Fusing each odd plus-minus step with its forced subsequent halving into a single divide-by-4 step gives `divstep2` starting at $\delta = 0$:
$$\mathrm{divstep2}(\delta, f, g) = \begin{cases}
(\delta + 1,\, f,\, g/2) & \text{if } g \equiv 0 \pmod 2,\\
(1 - \delta,\, g,\, g') & \text{if } g \equiv 1 \pmod 2 \land \delta > 0,\\
(\delta + 1,\, f,\, g') & \text{if } g \equiv 1 \pmod 2 \land \delta \le 0,
\end{cases}$$
where for odd $f, g$, $g' = (g - f)/4$ if $4 \mid (g - f)$ and $g' = (g + f)/4$ otherwise (exact division by $4$ is guaranteed because one of $g \pm f$ is $\equiv 0 \pmod 4$, determined solely by the bottom 2 bits of $f$ and $g$).

### Theorem 7 (`SafeGCD.divstep2_exact_minimax`)
*For every $n \ge 1$:*
1. *(Upper bound)* For all odd $f$ and $0 \le g \le f < 2^n$, `2n - 1` iterations of `divstep2` from $(0, f, g)$ terminate with $g_{2n-1} = 0$ and $|f_{2n-1}| = \gcd(f, g)$.
2. *(Exact matching lower bound)* There exist odd $f$ and $0 \le g \le f < 2^n$ such that $g_{2n-2} \neq 0$.

**Proof (`SafeGCD/Divstep2.lean`).** Define the exact squared weighted-box Lyapunov potential
$$\Phi(\delta, f, g) = \max\big(2^{-\delta} f^2,\; 2^\delta g^2\big).$$
- *Even step:* $2^{-(\delta+1)} f^2 = \frac{1}{2} (2^{-\delta} f^2)$ and $2^{\delta+1} (g/2)^2 = \frac{1}{2} (2^\delta g^2)$, so $\Phi' = \frac{1}{2} \Phi$.
- *Odd non-swap ($\delta \le 0$):* $2^{-(\delta+1)} f^2 = \frac{1}{2}(2^{-\delta} f^2)$, and by $(g \pm f)^2 \le 2 g^2 + 2 f^2$ together with $2^\delta \le 2^{-\delta}$ (since $\delta \le 0$):
  $$2^{\delta + 1} \left(\frac{g \pm f}{4}\right)^2 \le \frac{2^\delta g^2 + 2^\delta f^2}{4} \le \frac{2^\delta g^2 + 2^{-\delta} f^2}{4} \le \frac{1}{2}\Phi.$$
- *Odd swap ($\delta \ge 1$):* $2^{-(1-\delta)} g^2 = \frac{1}{2} (2^\delta g^2)$, and using $2^{-\delta} \le \frac{1}{4} 2^\delta$ (since $\delta \ge 1$):
  $$2^{1 - \delta} \left(\frac{g \pm f}{4}\right)^2 \le \frac{2^{-\delta} g^2 + 2^{-\delta} f^2}{4} \le \frac{2^\delta g^2 + 2^{-\delta} f^2}{4} \le \frac{1}{2}\Phi.$$
- *Termination + parity:* Initially $\Phi_0 = f^2 \le (2^n - 1)^2 < 2^{2n}$, so after $k = 2n - 1$ steps, $\Phi_k \le 2^{-(2n-1)} \Phi_0 < 2$, hence $2^{\delta_k} g_k^2 < 2$ and $2^{-\delta_k} f_k^2 < 2$. Since $f_k$ is odd ($f_k^2 \ge 1$), $2^{-\delta_k} < 2 \implies \delta_k \ge 0$. Moreover, $\delta_k \equiv k \pmod 2$, so at odd $k = 2n - 1$, $\delta_k$ is odd, forcing $\delta_k \ge 1$. Then $2 g_k^2 \le 2^{\delta_k} g_k^2 < 2 \implies g_k^2 < 1 \implies g_k = 0$.
- *Lower bound:* For $n = 1$, $(1, 1)$ has $g_0 = 1 \neq 0$. For $n \ge 2$, $(f, g) = (2^n - 1, 2^{n-1})$ undergoes $n - 1$ even steps to $(n - 1, 2^n - 1, 1)$, one swap step (since $4 \mid (1 + (2^n - 1)) = 2^n$) to $(2 - n, 1, 2^{n-2})$, and $n - 2$ even steps to $(0, 1, 1)$, so $g_{2n-2} = 1 \neq 0$. $\square$

---

## 5. Pillar 4: Reversible Quantum EEA (`arXiv:2607.13816`, Appendix A.1)

In the 835-logical-qubit quantum ECDLP circuit of Luo et al. (`arXiv:2607.13816`), modular inversion is modeled as executing four reversible phases per binary quotient bit of the Euclidean algorithm on $(p, x)$ with $1 \le x$ and $2x < p$, giving step count $N = 4 \cdot \mathrm{eeaBitWeight}(p, x)$ under that four-phase cost model, where Lean verifies bounds on the quotient-weight function
$$\mathrm{eeaBitWeight}(a, b) = \begin{cases} 0 & \text{if } b = 0,\\ (\lfloor \log_2(a/b) \rfloor + 1) + \mathrm{eeaBitWeight}(b, a \bmod b) & \text{if } b > 0. \end{cases}$$

### 4-Row Polyhedral Antinorm
Let $\lambda = (2 + \sqrt{3})^{1/3}$ (minimal polynomial $\lambda^6 - 4\lambda^3 + 1 = 0$) and define $F(a, b) = \min_{0 \le j \le 3} u_j \cdot (a, b)$ using the four rows of `arXiv:2607.13816` Appendix A.1:
$$u_0 = (\lambda^3 - 1,\; 1),\quad u_1 = (\lambda^2,\; \lambda^5 - 3\lambda^2),\quad u_2 = (5\lambda^2 - \lambda^5,\; 4\lambda^2 - \lambda^5),\quad u_3 = (9\lambda - 2\lambda^4,\; 5\lambda - \lambda^4).$$
On the cone $0 \le b \le a$, we prove in `SafeGCD/QuantumEEA.lean`:
1. All 16 normalized transitions for $q = 2^s$ ($s \in \{0, 1, 2, 3\}$) satisfy $\lambda^{s+1} F(a, b) \le F(2^s a + b, a)$: 15 via exact algebraic identities or single-row cone dominance, and $(j=0, s=1)$ via the rational convex combination $\frac{5}{6} u_0 + \frac{1}{6} u_1$, with every strict polynomial inequality certified over $\lambda \in (1.55113, 1.55114)$.
2. For $s \ge 4$, $2^s \ge \lambda^{s+2}$ gives $\lambda^{s+1} F(a, b) \le \lambda^{s+2} a F(1, 0) \le 2^s a F(1, 0) \le F(2^s a + b, a)$.
3. Strong induction over Euclidean remainders (with base case $\lambda^{\lfloor \log_2 q \rfloor + 1} F(2, 1) \le \lambda^2 F(q, 1)$ for all $q \ge 2$) proves $\lambda^{\mathrm{eeaBitWeight}(a, b)} F(2, 1) \le \lambda^2 F(a, b)$ for all $1 \le b < a$—stated for all integers $p, x$ with $2x < p$, not only prime $p$.

### Theorems 8–10 (`SafeGCD/QuantumEEA.lean`)
- **Theorem 8 (`eea_bitWeight_polyhedral_upper_bound`):** For all $p, x \in \mathbb{N}$ with $1 \le x$ and $2x < p$ (not restricted to prime $p$), monotonicity and positive homogeneity give $F(p, x) \le F(p, p/2) = \frac{p}{2} F(2, 1)$, cancelling $F(2, 1) > 0$ to yield
  $$2 \lambda^{\mathrm{eeaBitWeight}(p, x)} \le \lambda^2 p.$$
  Since $\lambda < 2$, for any $p < 2^n$ ($n \ge 1$) we get $\lambda^{W - 1} < 2^n$, hence $(2 + \sqrt{3})^{W - 1} < 2^{3n}$ and $W \le \lceil \frac{3}{\log_2(2 + \sqrt{3})} n \rceil$.
- **Theorem 9 (`eea_secp256k1_exact_and_p521`):** Notice that `arXiv:2607.13816`'s ceiling formula evaluates at $n = 256$ to $\lceil 404.217 \rceil = 405$ ($N \le 1620$). Directly from our un-rounded inequality $2 \lambda^W \le \lambda^2 p < \lambda^2 \cdot 2^{256}$, if $W \ge 405$ then $\lambda^{403} < 2^{255}$, i.e., $(2 + \sqrt{3})^{403} < 2^{765}$, which is **false** since $(2 + \sqrt{3})^{403} > (2131/571)^{403} > 2^{765}$. Hence $W \le 404$ (implying $N = 4W \le 1616$ under the four-phase cost model) for all $2x < p < 2^{256}$. Conversely, the alternating-quotient pair `altPair 134` is coprime, satisfies $p_{134} < 15 \cdot 2^{252} < 2^{256} - 2^{32} - 977$, and attains $W = 3 \cdot 134 + 2 = 404$, proving that `404` is the exact minimax over all 256-bit moduli $p < 2^{256}$ (and over all moduli strictly below the `secp256k1` prime; it does not assert attainment specifically at $p = p_{\mathrm{secp256k1}}$). Similarly, at $n = 521$, $(2 + \sqrt{3})^{274} > 2^{520}$ rules out $W \ge 824$, proving $W \le 823$ (implying $N = 4W \le 3292$ under the four-phase cost model).
- **Theorem 10 (`eea_bitWeight_asymptotic_sharpness`):** Defining `altInner 0 = (1, 0)`, `altInner (k+1) = (3a + b, 2a + b)`, and `altPair k = (2a + b, a)`, we prove by induction and exact Binet formulas over $\mathbb{Q}(\sqrt{3})$ that for every $k \ge 1$, `altPair k` is coprime with $1 \le x$, $2x < p$, $\mathrm{eeaBitWeight}(p, x) = 3k + 2$, and $p \le (1 + 2/\sqrt{3})(2 + \sqrt{3})^k$. *(Indexing note: `arXiv:2607.13816` Appendix A.1 uses a sharpness family with $N_k = 12k + 16$, i.e. $W = 3k + 4$; our `altPair k` for $k \ge 1$ uses quotient sequence $[2, (1, 2)^k]$ giving $W = 3k + 2$, $N = 12k + 8$, differing by a constant base-case offset while achieving the same asymptotic constant $3/\log_2(2 + \sqrt{3})$ and directly attaining $W = 404 = 3 \cdot 134 + 2$ at $k = 134$.)*

---

## 6. Verification Summary

All ten theorems are completely formalized in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`. Local pre-submission checks verified:
- `lake build`: 2,106 jobs, 0 errors, 0 warnings.
- `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]` on all 10 declarations.
- `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox`: `Your solution is okay!` across Lean paranoid, `lean4lean` (17,888 declarations), `nanoda`, `con-leche` (17,891 declarations, `--verified`), `con-ron` (17,891 declarations, `--verified`), and Lean default kernels (separate from Palomar Registry's recorded sandboxed mechanical CI verification).

---

## References

1. D. J. Bernstein and B.-Y. Yang, *Fast constant-time gcd computation and modular inversion*, IACR ePrint 2019/266; IACR TCHES 2019(3), 340–398 (Section 8.6, Theorem 11.2, Appendix F.1).
2. R. P. Brent and H. T. Kung, *A systolic VLSI array for integer GCD computation*, Proceedings of the 7th IEEE Symposium on Computer Arithmetic (ARITH-7), 1985, pp. 118–125 (Algorithm PM).
3. P. Wuille, *Bounds on divsteps iterations in safegcd*, `https://github.com/sipa/safegcd-bounds` (`README.md` and `genproofhd.md`).
4. R. O'Connor, *Coq 8.13 proofs of 256-bit `divsteps` (724) and `hddivsteps` (590) bounds*, `https://github.com/sipa/safegcd-bounds/tree/master/coq` (Blockstream, 2021).
5. R. O'Connor and A. Poelstra, *Formal Verification of the Safegcd Implementation*, `arXiv:2507.17956` (2025) (Coq/VST verification of `libsecp256k1`).
6. H. Luo, Z. Yang, J. Luo, Z. Wang, Y. Su, X. Sun, L. Li, and T. Li, *Quantum Algorithm for Elliptic Curve Discrete Logarithms with Space-Efficient Point Addition*, `arXiv:2607.13816` (2026), Appendix A.1.
