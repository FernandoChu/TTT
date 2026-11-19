import Papers.TTT.Readme

/-!
# Papers

The statements of papers formalized in this library, one folder each:

* `TTT/`: *Directed type theory, with a twist* (Chu, North). `Readme.lean` restates each numbered
  definition and result of the paper with one `recall`, and `Statements.lean` bundles those that
  the library splits into several declarations. `HomContexts.lean` proves the two results that are
  about the paper's contexts rather than the library's: the context extended by a Hom-type is the
  twisted arrow category (Example 18), and by its twist the arrow category (Proposition 31).
-/
