# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Li, Morgan and Siegrist’s Question on the Least Modulus of a Mittag–Leffler Zero

## Original statement

    For every real $\alpha$ with $1<\alpha<2$, let $\lambda_{\alpha-2}$ be the smallest positive real zero of $F_\alpha$. Does $\lambda_{\alpha-2}\leq |z|$ hold for every $z\in\mathbb C$ satisfying $F_\alpha(z)=0$?

## Source or original work

    Yulong Li, Rachel Morgan and Michael Siegrist, Concavity structure of fractional differential equations and zeros of Mittag–Leffler functions, The Journal of Analysis, 2026. Section Six, the paragraph after Theorem Six dot Three and before its proof.

## Definitions and assumptions

    For $1<\alpha<2$ define
    $$F_\alpha(z)=E_{\alpha,\alpha-2}(-z)=\sum_{n=0}^{\infty}\frac{(-z)^n}{\Gamma(\alpha n+\alpha-2)},\qquad z\in\mathbb C.$$
    Here $E_{\alpha,\beta}$ is the two-parameter Mittag–Leffler function and $\Gamma$ is the gamma function. The series defines an entire function. The paper establishes the existence of the first positive real zero.

## Source attribution

Authors: Yulong Li, Rachel Morgan, Michael Siegrist

Location: Section Six, the paragraph after the statement of Theorem Six dot Three and before its proof, on page forty of the PDF.

Li, Morgan and Siegrist posed the least-modulus question. Theorems 6.2 and 6.3 establish the existence and ordering of the first positive real zeros.

Previous manuscript commit: `b98d910f75f6e486cf00183ef9b3d332f2a1ccd9`

## 中文题面

对每个满足 $1<\alpha<2$ 的实数 $\alpha$，令 $\lambda_{\alpha-2}$ 为 $F_\alpha$ 的最小正实零点。对每个满足 $F_\alpha(z)=0$ 的 $z\in\mathbb C$，是否都有 $\lambda_{\alpha-2}\leq |z|$？
