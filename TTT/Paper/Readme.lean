import Paper.Statements

/-!
# Directed type theory, with a twist

The paper *Directed type theory, with a twist* (Chu, North) introduces Twisted Type Theory, whose
semantics is in the category models over `Cat`: dependent 2-sided fibrations (D2SFibs) and their
straightening give the twist of a type, from which come Hom-types with introduction, elimination
and computation rules, twisted function types, and the opposites of Σ-types, and with them a
synthetic proof of the Yoneda lemma.

`Paper/Statements.lean` states the paper's definitions and results that link to the formalization,
in its order, each as one declaration named after its number in the paper (`Paper.definition2`, …,
`Paper.proposition55`), which the paper links to in the documentation. Its type is the statement
and its value the declarations of the library, so that the build checks the statement against
them. A result that the library splits into several declarations is bundled, with `∧` for
propositions, `×` for data and `×'` for both, and its docstring lists the components, each with its
declaration in the library.

As in the paper (Section 9), uniqueness of empty types is assumed, as the axiom `emptyUnique`
(`Logic/EmptyUnique`). It gives op-Disc and Hom-Disc (Propositions 20 and 22), Twist-Disc
(Proposition 35), through op-Disc as a rewrite rule, and so Lemma 48 and Corollary 49.
-/
