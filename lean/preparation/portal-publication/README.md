# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A linear lower bound for the Pauli hierarchy on odd complete graphs

## Original statement

    For each odd integer $n\ge 3$, let $K_n$ be the complete graph on $n$ vertices with every edge of weight one. Its quantum Max Cut Hamiltonian is
    $$H_n=\sum_{1\le i<j\le n}\frac{I-X_iX_j-Y_iY_j-Z_iZ_j}{4},$$
    where $X_i,Y_i,Z_i$ are the Pauli matrices acting on qubit $i$. Its maximum eigenvalue is $\mu_{\max}(H_n)=(n+3)(n-1)/8$. Let $\ell_*(n)$ be the least positive integer $\ell$ such that the complex Pauli relaxation value $\operatorname{NPA}_{\ell}(\operatorname{Pauli}(H_n))$ equals $\mu_{\max}(H_n)$.
    
    Prove that there are a real constant $c>0$ and an integer $N\ge 3$ such that, for every odd integer $n\ge N$, one has $\ell_*(n)\ge cn$.

## Source or original work

    Takahashi and coauthors, arXiv preprint 2307.15688, version three. Section Four, subsection C, printed pages sixteen and seventeen, in the discussion following Equation one hundred and one, immediately before Theorem Four dot Five.

## Definitions and assumptions

    At each positive level $\ell$, use the Hermitian letters $x_i,y_i,z_i$ for all $n$ vertices. Let $\Gamma_\ell$ consist of all words of length at most $\ell$, including the empty word $1$. A feasible complex moment functional $L$ is defined on words of length at most $2\ell$ and extended linearly to their span. It satisfies $L(1)=1$ and $L(w^*)=\overline{L(w)}$, where $w^*$ reverses the letters of $w$. The moment matrix $(L(u^*v))_{u,v\in\Gamma_\ell}$ is positive semidefinite. For each relation $r=0$ below, require $L(urv)=0$ for all words $u,v$ with $|u|+2+|v|\le 2\ell$.
    $$a_i^2-1=0,\qquad a_i b_i+b_i a_i=0\quad(a\ne b),\qquad a_i b_j-b_j a_i=0\quad(i\ne j),\qquad a,b\in\{x,y,z\}.$$
    Here $i,j$ range over all vertices. The relaxation value is the supremum of the feasible real objective values
    $$\sum_{1\le i<j\le n}\frac{1-\operatorname{Re}L(x_ix_j)-\operatorname{Re}L(y_iy_j)-\operatorname{Re}L(z_iz_j)}{4}.$$
