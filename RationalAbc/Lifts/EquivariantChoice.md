# Why Equivariant Choice and Independence Extension Work

## The Core Mechanism: Orbit–Stabilizer Transport

Every theorem in `RationalAbc/Lifts/EquivariantChoice.lean` rests on a single geometric principle: a group action transports both a *configuration* and a *witness* attached to it (`transport_witness`). Given a base configuration $a$ and a witness $x$ satisfying a $G$-invariant relation $R(a, x)$, any conjugating symmetry $g \in G$ with $\mathrm{move}\,g\,a = b$ automatically delivers the transported witness $g \cdot x$ for $b$.

Upgrading existential witness transport into a *well-defined equivariant function* $f : \alpha \to X$ introduces one obstruction: two symmetries $g, k \in G$ may satisfy $g \cdot a_0 = k \cdot a_0$. Then $k^{-1} g$ lies in the stabilizer $\mathrm{Stab}_G(a_0)$. Requiring $\mathrm{Stab}_G(a_0) \subseteq \mathrm{Stab}_G(x_0)$ eliminates this ambiguity (`orbit_value_unique`):

$$g \cdot x_0 = k \cdot \bigl((k^{-1} g) \cdot x_0\bigr) = k \cdot x_0.$$

On the orbit $G \cdot a_0$, the formula $f(g \cdot a_0) := g \cdot x_0$ is then canonical and automatically equivariant (`orbit_map_equivariant`), because $f(h \cdot (g \cdot a_0)) = (hg) \cdot x_0 = h \cdot (g \cdot x_0)$.

Because orbits partition $\alpha$ into $G$-invariant blocks, *global* equivariance on all of $\alpha$ requires equivariant behavior on $\alpha \setminus (G \cdot a_0)$ as well. If $a \notin G \cdot a_0$, then $g \cdot a \notin G \cdot a_0$ for every $g \in G$ (otherwise $g^{-1} k \cdot a_0 = a$). Assigning a globally fixed element `defaultValue` outside the orbit therefore guarantees $f(g \cdot a) = \mathrm{defaultValue} = g \cdot \mathrm{defaultValue} = g \cdot f(a)$ (`exists_equivariant_orbit_map`).

## Forgetting Auxiliary Data via Stabilizer Dominance

The key subtlety in `equivariant_choice` is that the defining formula $F : \beta \to X$ may inspect a richer state $b \in \beta$ (such as a pair $(E, Z)$ or $(A_1, A_2)$), whereas the output function $f : \alpha \to X$ depends only on a projection `index b` (such as $E$ or $A_1$). Why can $f$ discard the auxiliary coordinate?

The answer is stabilizer dominance (`hfix`): $F(b_0)$ must be fixed by the *larger* group $\mathrm{Stab}_G(\mathrm{index}\,b_0)$, not merely $\mathrm{Stab}_G(b_0)$. Even symmetries that disturb the hidden coordinate $Z$ or $A_2$ leave $F(b_0)$ unchanged whenever they fix `index b₀`. Consequently, $f$ is well-defined on $G \cdot \mathrm{index}(b_0)$. For any admissible $b \in \mathrm{Adm}$, simultaneous conjugation `move g b₀ = b` carries visible and hidden data together, and `transport_witness` chains:

$$f(\mathrm{index}\,b) = f(g \cdot \mathrm{index}\,b_0) = g \cdot f(\mathrm{index}\,b_0) = g \cdot F(b_0) = F(\mathrm{move}\,g\,b_0) = F(b).$$

## Three Lift-Family Arguments, One Transport Engine

Three distinct modules in MIT Project 11 instantiate `transport_witness` on different relations $R$:

| Source | Reading Theorem | State `move` | Relation $R(b, x)$ |
| :--- | :--- | :--- | :--- |
| `P.M42538` | `choose_model` | $(E, Z) \mapsto (g \cdot E, g \cdot Z)$ | $f(E) = x$ (fixing $Z$) |
| `P.M43316` | `choose_fourth_term` | $(E, E_2) \mapsto (g \cdot E, g \cdot E_2)$ | $f(E) = x$ (joint pair) |
| `P.M27786` | `extend_independence` | $(T, W) \mapsto (g \cdot T, g \cdot W)$ | $\mathrm{Indep}((x, T), W)$ |

- In **`choose_model`**, $Z$ is held fixed by `g` while $E_0 \mapsto E$; conditional equivariance on $\mathrm{Stab}_G(Z)$ converts $g \cdot F(E_0)$ into $F(E)$.
- In **`choose_fourth_term`**, both draws move via $(A_1, A_2) \mapsto (E, E_2)$, and joint equivariance collapses $g \cdot F(A_1, A_2)$ into $F(E, E_2)$.
- In **`extend_independence`**, no orbit function is built at all. First, a symmetry $\sigma$ shifts the finite coordinate support $I$ of $Z$ to a disjoint set $J$, yielding a base witness $\mathrm{Indep}((E, T), \sigma \cdot Z)$ from disjointness (`hsep`). Then `transport_witness` pushes this independence relation along a symmetry $g$ satisfying $g \cdot T = T$ and $g \cdot (\sigma \cdot Z) = Z$, directly giving $\mathrm{Indep}((g \cdot E, T), Z)$.

All three arguments share the same group-theoretic core: manufacture a witness at one generic or support-separated configuration, then invoke a joint conjugation theorem (`conj'`) to transport that witness into arbitrary admissible position.

## Exact MIT Project 11 Citations

- **`P.M42538` (`w439130.E.w999802`, lines 12–37)**:
  - Lines 12–20 (`w340348.w881351`): Proves conditional equivariance $g \cdot F(V) = F(g \cdot V)$ whenever `w205776 g Z = Z`, using `ha : v050344 Z a` and local-lift equivariance `w700113` (`hF` in `choose_model`).
  - Lines 25–27 (`w261461`, `w264918`): Samples the generic independent draw `E₀` valued in `ZMod (p ^ j)`.
  - Lines 28–29 (`w179931`): Proves $\mathrm{Stab}_G(E_0)$-invariance `v050344 E₀ (F (w136914 E₀))` by `w348128` monotonicity (`hfix` in `choose_model`).
  - Lines 30–31 (`w621449`, `w963006`): Constructs the globally equivariant orbit map `w963006 E₀ (F (w136914 E₀))` (`exists_equivariant_orbit_map`).
  - Lines 32–37 (`conj'`, `w470654`, `w881351`): Conjugates $(E_0, Z) \mapsto (E, Z)$ via `g`, then chains orbit evaluation (`w470654`) and conditional equivariance (`w881351`) to prove `f E = F (w136914 E)`.
- **`P.M43316` (lines 13–28, 33–46, as cited in the reading edition)**:
  - Lines 13–28 establish generic-pair equivariance and stabilizer conditions; lines 33–46 build the equivariant orbit extension `choose_fourth_term` over admissible pairs $(E, E_2)$.
- **`P.M27786` (lines 7–26, as cited in the reading edition)**:
  - Lines 9–13 formalize finite-coordinate dependence (`SupportedOn` and `SupportedOn.pair`).
  - Lines 7–26 (and lines 21–26 for witness transport) separate supports via $\sigma$ (`Disjoint I J`) and conjugate $(T, \sigma \cdot Z) \mapsto (T, Z)$ to prove `extend_independence`.

## Abstraction Boundaries

This module separates the group-theoretic orbit–stabilizer and transport arguments of `P.M42538`, `P.M43316`, and `P.M27786` from the measure-theoretic locality, generic-draw existence (`w264918`), conditional-expectation invariance (`w348128`), and conjugation (`conj'`) lemmas of the ambient probability space, keeping each of those inputs as an explicit algebraic hypothesis.
