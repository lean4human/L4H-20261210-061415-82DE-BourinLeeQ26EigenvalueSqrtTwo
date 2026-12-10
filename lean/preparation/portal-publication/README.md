# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The optimal eigenvalue constant in Bourin–Lee Question 2.6

## Original statement

    Is $\sqrt{2}$ the least real constant $c$ such that for all positive integers $n,m$, every family $X_1,\ldots,X_m\in M_n(\mathbb C)$, and every integer $j\ge 0$, the following inequality holds?
    $$
    \lambda_{1+3j}^{\downarrow}\!\left(\left|\sum_{k=1}^{m}X_k\right|_{\mathrm{sym}}\right)
    \le c\,\lambda_{1+j}^{\downarrow}\!\left(\sum_{k=1}^{m}|X_k|_{\mathrm{sym}}\right).
    $$
    Corollary 2.4 establishes the inequality with $c=\sqrt{2}$.

## Source or original work

    Jean-Christophe Bourin and Eun-Young Lee, Triangle inequalities for the operator symmetric modulus, arXiv:2602.19607v1 (23 February 2026). §2, Question 2.6, printed and PDF p. 4, directly after Corollary 2.5. The first of the two corollaries named in the question is Corollary 2.4 on p. 3. Journal DOI 10.1090/proc/17861.

## Definitions and assumptions

    For a complex square matrix $X$, write $X^*$ for its conjugate transpose, $|X|=(X^*X)^{1/2}$ for its right modulus, and $|X|_{\mathrm{sym}}=\tfrac12\bigl(|X|+|X^*|\bigr)$ for its symmetric modulus. The square root is the positive semidefinite one. For a positive semidefinite matrix $H\in M_n(\mathbb C)$, $\lambda_r^{\downarrow}(H)$ is its $r$th largest eigenvalue counted with multiplicity, with $\lambda_r^{\downarrow}(H)=0$ for $r>n$.
