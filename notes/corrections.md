# Corrections found by the formalization

This note lists, in our own words, what changes in Eisenbarth, Davis and Gravagne, *Stability of simultaneously triangularizable switched systems on hybrid domains*, Electronic Journal of Differential Equations 2014 (2014), No. 63, pp. 1–19. Read it next to the published article.

Lean names are in the namespace `SwitchedTri`. The Lean theorems prove the corrected statements.

## Statements

| Place | Correction | Reason | Lean |
| --- | --- | --- | --- |
| Theorems 4.3 and 4.9, Corollary 4.10 | Assume that the spectra lie in the Hilger circle of an upper bound $M$ of the graininess. If the graininess attains its maximum, for example if its values form a compact set, this is the printed hypothesis. | The proofs use $\mu_{\max}$, which need not exist. Take graininesses $\mu_k=1-\frac1{2(k+2)^2}$ and $A=\begin{pmatrix}-2&1\\0&-2\end{pmatrix}$. Then $A$ is Hilger at every $t$, but there is an unbounded solution. So the system is not exponentially stable and has no Lyapunov function $x^TPx$ with constant $P$. | `theorem_4_3`, `theorem_4_9`, `theorem_4_9_attained`, `counterexample_4_3` |
| Corollary 4.11 | Assume also that the family is compact. | The scalars $-1/(k+2)^2$ on $\mathbb N_0$ commute and are Hilger. Using each of them once gives a solution that stays above $1/2$. | `corollary_4_11`, `counterexample_4_11` |
| Theorem 5.2, complete version | For finitely many matrices, assume that each $A_j$ is Hilger at a point $\tau_j$, with different points for different matrices. | Complete admissibility allows two matrices to need the same point. On $\{0\}\cup\{\frac1{10}+n\}$ the scalars $-15$ and $-16$ are Hilger at $t=0$ only. For uncountable compact families a complete signal can fail to exist, because the time scale can be countable. | `theorem_5_2_complete`, `counterexample_5_2_finite`, `counterexample_5_2_complete` |
| Corollary 5.3 | Replace "$A_{i(t)}$ is Hilger" by $g(\lambda,\mu(t))\le-\varepsilon$ for all $t$ and all eigenvalues of $A_{i(t)}$. For finitely many matrices and graininesses the printed condition is enough. | On $\mathbb N_0$ take $A_k=\begin{pmatrix}-2+\delta_k&1\\0&-2+\delta_k\end{pmatrix}$ with $\delta_k=1/(k+2)^2$, their limit, and $i(k)=k$. The family is compact and every active matrix is Hilger, but there is an unbounded solution. | `corollary_5_3`, `corollary_5_3_finite`, `counterexample_5_3` |
| Theorem 2.9 (2), as quoted | Add the hypothesis $\operatorname{spec}(A)\subset\mathcal S_{\mathbb C}(\mathbb T)$. | $A=0$ is uniformly regressive, and $x^\Delta=0$ is not exponentially stable. | `theorem_2_9_2`, `counterexample_2_9` |
| Definition 2.7 and Theorem 2.9 (2) | In Theorem 2.9 (2) the constant $\gamma$ may depend on $t_0$. | Definition 2.7 asks for one $\gamma$ for all $t_0$. Take $\lambda=-5$ and longer and longer blocks of graininess $1$, separated by much longer blocks of graininess $\frac14$. Then $\lambda\in\mathcal S_{\mathbb C}(\mathbb T)$ is uniformly regressive, but solutions grow by $4^k$ over a block of length $k$. | `theorem_2_9_2`, `counterexample_2_9_uniform` |
| Theorem 2.9 (2) | Assume that the graininess is bounded. | The estimate uses $e_{-\lambda}$ with $-\lambda$ positively regressive, so $\mu\le1/\lambda$. With unbounded graininess no system satisfies Definition 2.7, but $\mathcal S_{\mathbb C}(\mathbb T)$ can still contain uniformly regressive numbers, for example $-1$ if rare, growing gaps are inserted in $\frac12\mathbb N_0$. | `theorem_2_9_2`, `mu_le_of_posRegressive` (the example is not in Lean) |
| Definitions 2.7 and 3.2 | The estimate is for $t\ge t_0$. | For $t<t_0$ it would bound solutions backward in time. On $\mathbb N_0$ the matrix $\operatorname{diag}(-\frac12,-\frac34)$ is exponentially stable, and no $\gamma,\lambda$ give the estimate for all $t,t_0$. | `GUES`, `counterexample_backward` |
| Theorem 4.2 | The matrix has to be Hermitian. | The matrix $M=\begin{pmatrix}1&-3\\0&1\end{pmatrix}$ has positive leading principal minors, and $x^TMx=-1$ for $x=(1,1)^T$. | `sylvester`, `counterexample_sylvester` |
| Definition 2.5 and Lemma 2.6 | If a Hilger matrix has to be regressive, this is a separate condition. The results here do not need it. | $\lambda=-1/\mu$ satisfies $g(\lambda,\mu)<0$. | `center_mem_hilgerCircle` |
| Definition 4.4 | $M$ is invertible and may be complex. | Needed for $M^{-1}$ and for Example 4.12. | `SimTri` |
| Definition 4.7 | Allow complex eigenvectors. | With real eigenvectors only matrices with real spectrum qualify, which excludes Example 4.12. Over $\mathbb C$ the converse of Theorem 4.8 also holds. | `MutuallyDeflatable`, `theorem_4_8`, `mutuallyDeflatable_of_simTriU` |
| The matrix $P=U^*DU$ | If $U$ is not real, take the real part of $U^*DU$. | $U^*DU$ can have nonreal entries. On real vectors both matrices give the same form. | `lyapP`, `quad_lyapP_complex` |
| Definition 5.5 | $i(\sigma^n(t_0))$ is the *first letter* of $\tilde\sigma^n(\mathcal O)$, for the starting point $t_0$. | The right side as printed is a sequence, not a letter. | `Associated` |
| Example 4.12, $T_1$ | The third column is $\left(\frac{-3+i}{\sqrt2},\frac{-3-i}{\sqrt2},-3\right)$. | Direct computation of $UA_1U^*$. | `Example412.conj_eq` |
| Example 4.12, $T_2$ | The entry $(1,3)$ is $-(-1)^{1/4}$, not $-(-1)^{1/3}$. | As above. | `Example412.conj_eq` |
| Example 4.12, $T_3$ | The entry $(1,2)$ is $0$, not $-1$. The determinants in the example belong to the correct matrices. | As above. | `Example412.conj_eq`, `Example412.det_neg_LTa_Tr` |
| Example 5.4, triangularization | It is $UA_iU^*$ that is upper triangular, not $U^*A_iU$. The formula $P=U^*DU$ and the printed $P$ are right. | Direct computation. | `Example54.conj_eq`, `Example54.P_eq` |

## Proofs repaired

| Place | Repair | Lean |
| --- | --- | --- |
| Lemma 3.4 | The step from $\mathcal L(A,P_0,\mu_{\max})\prec0$ to the same inequality with $A^TP_0A$ replaced by $\lambda_{\max}\{A^TP_0A\}I$ is not valid. For $A=\operatorname{diag}(-1,-10)$, $P_0=I$, $\mu=\frac3{20}$ the first holds and the second fails. The lemma follows directly from $\mu\,x^TA^TP_0Ax\le\mu_{\max}\,x^TA^TP_0Ax$. | `lemma_3_4`, `counterexample_proof_3_4` |
| Theorem 4.9 | The $J_d$ need a common bound over the family. We choose $D$ from an upper bound for the entries and a uniform bound $g\le-\varepsilon$. This also gives a uniform decay rate, and so exponential stability. | `exists_diag`, `exists_common`, `gues_of_uniform` |
| Theorem 5.2 | The maximum of $J_j$ over the closure of $S_\mu$ need not be finite, since $g=0$ is possible on its boundary. Instead we choose finitely many matrices, by compactness of the set of graininesses, so that $g\le-\varepsilon$ along the signal. The signal depends only on $\mu(t)$ and $A_{i(t)}$ is rd-continuous. Compactness of the family is not needed. | `exists_selector`, `theorem_5_2` |
| Theorem 5.7 | Choose one $m_j>0$ for each matrix with $\operatorname{spec}(A_j)\subset\mathcal H_{m_j}$. Any steps between a positive constant and $m_{s_k}$ work. The lower bound keeps the set closed and unbounded. | `theorem_5_7` |

In Theorems 4.3, 4.9 and Corollary 5.3 the counterexamples exclude a *constant* $P$, which is what the paper constructs. They also exclude exponential stability, except `counterexample_5_2_finite`, which is about the Hilger condition and constant $P$ only.

A short way to state the first correction is to put $\mu_{\max}:=\sup\mu(t)$, attained or not, and to call a constant matrix Hilger if its spectrum lies in $\mathcal H_{\min}=\mathcal H_{\mu_{\max}}$. Then Theorems 4.3 and 4.9 and Corollary 4.10 hold as printed.

## Smaller points

- Definition 2.3: the conditions should read $\lambda\ne-1/\mu(t)$ and $\lambda>-1/\mu(t)$ for all $t$ with $\mu(t)>0$.
- Definition 3.3: $V$ is defined on $\mathbb R^n$, not on $\mathbb R^{n\times n}$.
- (3.5): the last term is $G^TP^\Delta G$, not $G^TP^\Delta G^T$. (3.3) is correct (`quad_deriv`).
- Proof of Theorem 4.3: in the formula for the entries the conjugate belongs to the first factor, $\bar t_{k,i}t_{k,j}$ (`neg_LTa_apply`). In (4.1) the second term of the numerator is a sum over $k<d$, and it needs its own summation sign or parentheses (`J`).
- Example 4.12: in the list of the $1,1$ entries the third matrix is $T_3$, not $T_2$. The $1,1$ entries, minors, determinants, $p_3=7/3$ and $P$ are correct (`Example412.minors`, `Example412.det_N`, `Example412.negDef`).
- Example 5.4: $J_2(A_1,\frac15)\approx4.1018$ (rounded), printed as $4.1017$. The spectrum $\{-35.19,-4.80\}$ belongs to $\mu_2$, not $\mu_1$; the spectrum for $\mu_1$ is positive, as the last line of the example says (`Example54.negDef_A`, `Example54.posDef_A2`).
- Example 5.4: the matrices are given to four decimals. In Lean they are defined by the printed triangular matrices and $U$, and they agree with the printed matrices to within $10^{-4}$ (`Example54.A_printed`).
