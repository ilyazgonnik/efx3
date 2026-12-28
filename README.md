# EFX for three types of goods

A Lean 4 proof that three types of indivisible goods always admit a complete allocation that is envy-free up to any good (EFX).

## Theorem

Let $`N`$ be a finite, nonempty set of agents and $`G = \{A,B,C\}`$ the set of types. Each type $`g`$ has $`s_g \in \mathbb{N}_0`$ copies. Agent $`i`$ assigns each copy of type $`g`$ a nonnegative value $`v_{ig}`$. Bundle values are additive.

```math
v_i(x) = \sum_{g \in G} v_{ig} x_g
```

There exists an allocation $`X \in \mathbb{N}_0^{N \times G}`$ that assigns every copy

```math
\sum_{i \in N} X_{ig} = s_g \qquad (g \in G)
```

and satisfies EFX.

```math
v_i(X_i) \ge v_i(X_j) - v_{ig} \qquad (i,j \in N,\ g \in G,\ X_{jg} > 0)
```

The inequality holds even when the removed copy has zero value to the observer.

[`EFX.exists_complete_efx`](EFX/Completion.lean)
