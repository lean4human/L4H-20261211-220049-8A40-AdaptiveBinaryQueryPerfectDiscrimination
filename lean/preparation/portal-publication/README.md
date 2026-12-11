# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can an adaptive binary query perfectly discriminate more states than in the Lee–Heinosaari construction?

## Original statement

    Do there exist positive integers $d$ and $n$ with $n>\lfloor 3d/2\rfloor$ and an ensemble of $n$ distinct states on $\mathbb C^d$ whose labels can be identified with certainty using a quantum measurement followed by a single binary query chosen from the measurement outcome? Equivalently, can such an ensemble attain $P_{\mathrm{post}}^{\mathrm{adap}}=1$?
    
    Lee and Heinosaari's construction attains $n=\lfloor 3d/2\rfloor$ in every dimension $d\ge 2$.

## Source or original work

    Hanwool Lee and Teiko Heinosaari posed this question in Perfect Discrimination of Non-Orthogonal Quantum States via Adaptive Post-Measurement Queries, the first version of their 2026 arXiv preprint. Maximal Number of Perfectly Distinguishable States, page five, first question in the closing paragraph after Equation Twenty-Six.

## Definitions and assumptions

    Let $X=\{1,\ldots,n\}$. Each label $x\in X$ has a prior $q_x>0$, with $\sum_{x\in X}q_x=1$, and a density matrix $\rho_x\succeq 0$ of trace one. The matrices $\rho_x$ are pairwise distinct, and mixed states are allowed.
    
    The receiver uses a finite positive operator-valued measure $\{M_z\}_{z=1}^{m}$ on $\mathbb C^d$, with $M_z\succeq 0$ and $\sum_{z=1}^{m}M_z=I_d$. For each outcome $z$, the receiver chooses a bipartition of $X$ and asks which cell contains the label. The sender replies truthfully with a bit $\ell\in\{0,1\}$. The guess $f_z(\ell)$ belongs to the indicated cell. Equivalently, choose distinct labels $f_z(0)$ and $f_z(1)$ for each outcome. A bipartition separating them implements these guesses. Perfect discrimination means that such a strategy attains
    $$
    \sum_{z=1}^{m}\sum_{\ell\in\{0,1\}} q_{f_z(\ell)}
      \operatorname{tr}\!\bigl(\rho_{f_z(\ell)} M_z\bigr)=1.
    $$
