# EFX for three types of goods

A Lean 4 formalization of the existence of a complete EFX allocation for three types of indivisible goods.

## Theorem

Let $N$ be a finite, nonempty set of agents and $G=\{A,B,C\}$. Each type $g$ has $s_g\in\mathbb{N}_0$ copies. Agent $i$ values a bundle $x$ at $v_i(x)=\sum_{g\in G}v_{ig}x_g$, where $v_{ig}\ge 0$.

There exists an allocation $X\in\mathbb{N}_0^{N\times G}$ that assigns every copy,

$$
\sum_{i\in N}X_{ig}=s_g \qquad (g\in G),
$$

and is envy-free up to any good (EFX),

$$
v_i(X_i)\ge v_i(X_j)-v_{ig}
\qquad (i,j\in N,\ g\in G,\ X_{jg}>0).
$$

The inequality includes copies with $v_{ig}=0$.

[`EFX.exists_complete_efx`](EFX/Completion.lean)
