# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shchukin–van Loock conjecture on the higher-order EPR factorial bound for Gaussian states

## Original statement

    Let $\rho$ be any physical bipartite Gaussian state of two bosonic modes, including inseparable states. For each integer $n\ge 3$ and each $s\in\{-1,1\}$, does Eq. (79a) hold?
    $$
    \left\langle
    \bigl((\hat a^\dagger)^n+s\hat b^n\bigr)
    \bigl(\hat a^n+s(\hat b^\dagger)^n\bigr)
    \right\rangle_\rho \ge n!.
    $$

## Source or original work

    Shchukin and van Loock state the Gaussian-state clause of their conjecture in the final paragraph of §III.B, p. 10 of arXiv:1511.08444v1. Equation (79a) is in Theorem 5 on p. 9. The introduction on p. 1 specifies orders greater than four, which are $n\ge 3$ in Eq. (79a).

## Definitions and assumptions

    Write $\hat R=(\hat x_a,\hat x_b,\hat p_a,\hat p_b)^{\mathsf T}$ in the convention $[\hat R_j,\hat R_k]=i\Omega_{jk}$, where $\Omega=\begin{pmatrix}0&I_2\\-I_2&0\end{pmatrix}$ and $I_2$ is the $2\times2$ identity. The real symmetric covariance matrix $\Sigma$ satisfies $\Sigma+\tfrac{i}{2}\Omega\succeq 0$, and the mean $m\in\mathbb R^4$ is arbitrary. The characteristic function is
    $$
    \bigl\langle e^{i t^{\mathsf T}\hat R}\bigr\rangle_\rho
    =\exp\bigl(i t^{\mathsf T}m-\tfrac{1}{2}t^{\mathsf T}\Sigma t\bigr),
    \qquad t\in\mathbb R^4.
    $$
    The mode operators are $\hat a=(\hat x_a+i\hat p_a)/\sqrt{2}$ and $\hat b=(\hat x_b+i\hat p_b)/\sqrt{2}$. The brackets denote the expectation in $\rho$ with the operator order displayed in the formula.

## Source attribution

Authors: E. Shchukin, P. van Loock

Location: §III.B, p. 10, final paragraph before §IV, first clause of “Our conjecture”. The inequality is Eq. (79a) in Theorem 5, p. 9. See §I, p. 1, for the greater-than-fourth-order scope.

Shchukin and van Loock prove the centered $n=2$ Gaussian bound in Theorem 4 and Appendix E and give the all-order separable-state bound in Theorem 5. They report numerical checks of the higher-order conjecture on p. 10 and leave a rigorous proof open in arXiv:1511.08444v1.

Previous manuscript commit: `472288923cbacd91c5456eaeb2f87a3c7da1bd2b`

## 中文题面

设 $\rho$ 为任意物理的双模玻色高斯态，允许不可分态。对每个整数 $n\ge 3$ 和每个 $s\in\{-1,1\}$，式 (79a) 是否成立？
$$
\left\langle
\bigl((\hat a^\dagger)^n+s\hat b^n\bigr)
\bigl(\hat a^n+s(\hat b^\dagger)^n\bigr)
\right\rangle_\rho \ge n!.
$$
