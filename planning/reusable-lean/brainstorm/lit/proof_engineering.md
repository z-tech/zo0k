# Literature survey: proof engineering and automation for a reusable Lean 4 IOP-proof library

Written 2026-12-04 for the Zook / z-lean brainstorm. Toolchain target: Lean v4.35.0 + Mathlib.

## How this was read

Every source below was fetched on 2026-12-04. The "How read" field says what was fetched:

- **abstract only**: the arXiv, ePrint or venue abstract page.
- **docs page**: an official Lean reference or Mathlib doc page.
- **full text**: the PDF was converted with `pdftotext` and the cited passages were read.
- **README** or **blog**: the project page.

ePrint PDFs were not fetched. Where a fact comes from a Lean doc page, the URL is given. Where it comes from release notes, the version is given. Pages under
`lean-lang.org/doc/reference/latest/` were at 4.37.0-rc2 on the day of reading. The `grind` annotation and E-matching features were re-checked on the
`/doc/reference/4.35.0/` copies (sources 3–4) because those are the ones Zook can use.

Zook baseline used to judge applicability, from `brainstorm/LOG.md` checkpoint 1:

- 1,450 theorems; 771 of them are 1–5 lines long.
- 273 theorems have trivial proofs (rfl, one simp, one rw or one unfold, or an alias).
- Tactic counts: `have` 1329, `rw` 1240, `omega` 957, `simp only` 586, `unfold` 309, `grind` 0, `aesop` 10, `gcongr` 6.

The cost is therefore many small glue lemmas plus heavy index arithmetic, not long proofs.

Applicability scale: **high** means it directly removes a recurring Zook obligation class, **medium** means it helps one class or needs some up-front investment, **low** means it is marginal, and **none** means it does not apply.

---

## A. Proof engineering surveys and empirical studies

### 1. Ringer, Palmskog, Sergey, Gligoric, Tatlock: "QED at Large: A Survey of Engineering of Formally Verified Software"
- **Citation:** *Foundations and Trends in Programming Languages* 5(2–3), 2019; arXiv 2003.06458.
- **URL:** https://arxiv.org/abs/2003.06458
- **How read:** abstract only.
- **Techniques:** The abstract lists only the survey's topics: proof automation, proof organization and practical proof development. It names no specific techniques.
- **Applicability: low.** It is useful as a map of the field, not as a technique. The concrete items are in the primary sources below.

### 2. Matichuk, Murray, Andronick, Jeffery, Klein, Staples: "Empirical Study Towards a Leading Indicator for Cost of Formal Software Verification"
- **Citation:** ICSE 2015.
- **URL:** https://trustworthy.systems/publications/nictaabstracts/Matichuk_MAJKS_15.abstract
- **How read:** abstract only. Details below come from source 3, full text.
- **Techniques and findings:**
  - Across 15,018 lemmas (~215k lines of Isabelle), proof size grows **quadratically** with the size of the lemma *statement*. Statement size is measured as the number of unique definitions mentioned.
  - The correlation is much weaker unless statements are "idealised". Lemmas are often over-specified, with concrete terms given where parameters would suffice.
- **Actionable rule:** Minimize the number of distinct definitions mentioned in each statement. Abstract concrete terms into parameters or hypotheses. A statement that mentions k definitions costs roughly k² in proof.
- **Applicability: high.** Zook capstone statements mention many stage definitions. Splitting them into statements over fewer definitions, such as "stage law" and "composition law", is predicted to shrink proofs superlinearly.

### 3. Klein, Andronick, Keller, Matichuk, Murray, O'Connor: "Provably Trustworthy Systems"
- **Citation:** *Phil. Trans. R. Soc. A*, 2017.
- **URL:** https://www.trustworthy.systems/publications/full_text/Klein_AKMMO_17.pdf
- **How read:** full text.
- **Findings:**
  - The seL4 proofs exceed 600,000 lines and took more than 20 person-years.
  - Effort is linear in proof size, and proof size is quadratic in statement size. The authors conclude that "there is clearly a limit to how far one can scale this style of manually intensive software verification."
  - The proposed remedy is **code/proof co-generation**. Write code in a language designed for verification (Cogent), and have the compiler emit the refinement proof automatically. This cut verification effort "by around a third to a half".
  - Automated provers "require significant user input, such as invariants, or tailored settings, or tweaked theorem definitions that are amenable to automated proofs".
- **Actionable rules:**
  - Shift effort into *how definitions are written*, so that later proofs are mechanical.
  - Have generators emit correctness proofs alongside generated artefacts.
- **Applicability: medium.** For Zook this means stage functions written in a form a generic theorem consumes, for example the typed stage programs already in the pilot, rather than hand-proved bridges per stage.

### 4. Erbsen, Philipoom, Gross, Sloan, Chlipala: "Simple High-Level Code For Cryptographic Arithmetic — With Proofs, Without Compromises" (Fiat Cryptography)
- **Citation:** IEEE S&P 2019.
- **URL:** https://adam.chlipala.net/papers/FiatCryptoSP19/ (full PDF at https://www.wireguard.com/papers/erbsen-philipoom-gross-sloan-chlipala-fiat-2019.pdf)
- **How read:** abstract page and full text.
- **Findings:**
  - "Proof effort scales with the number and complexity of conceptually different algorithms, not their use cases."
  - Implement the general algorithm in the style that best shows its correctness argument, prove it **once** over parameters (lists of limb weights), then specialize by partial evaluation. Prior hand-written code for 2^255−19 needed 27× as many assertions as for 2^127−1, with the same argument.
  - The authors recommend the parametric approach "even when targeting a single configuration", for simplicity of code and proof.
  - Performance bottleneck: "reification, where repeated inefficient manipulation of terms and contexts by Ltac incurs significant overhead". Memory blows up at Qed time.
- **Actionable rules:**
  1. Prove one theorem per *distinct algorithm*, parameterized by the instance data, and instantiate it.
  2. Keep reification cheap.
- **Applicability: high.** Zook has parallel five-size and nine-size profile files (V04 / V04All, H04 / H04All), with a profile-indexed duplicate per size list. A single theorem over an arbitrary size list, instantiated by computation (`decide +kernel` on the concrete list), is exactly the Fiat pattern.

### 5. Wiedijk: "The de Bruijn Factor"
- **URL:** https://www.cs.ru.nl/~freek/factor/
- **How read:** web page.
- **Technique (metric):** The de Bruijn factor is the ratio of formal size to informal size. It is measured on **gzip-compressed** files (TeX against formal source), which neutralizes identifier length and whitespace. Typical values are about 4; reported values range from 0.44 to 8.8.
- **Applicability: medium (as a metric).** Report z-lean and Zook savings as compressed bytes as well as lines. This stops line-wrapping or name-shortening from counting as compression. A "per-paper-page" de Bruijn factor against ePrint 2026/391 would give a stable target.

### 6. Ringer, Sanchez-Stern, Grossman, Lerner: "REPLICA: REPL Instrumentation for Coq Analysis"
- **Citation:** CPP 2020.
- **URL:** https://popl20.sigplan.org/details/CPP-2020-papers/13/REPLICA-REPL-Instrumentation-for-Coq-Analysis
- **How read:** abstract only.
- **Findings (abstract):** A month of fine-grained data from intermediate to expert proof engineers showed patterns in fixing proofs and in changing programs and specifications. The abstract gives no numbers.
- **Applicability: low.** The method is relevant, though: instrument agent sessions (which lemmas get edited after a definition change) to find unstable APIs.

### 7. Ringer, Porter, Yazdani, Leo, Grossman: "Proof Repair across Type Equivalences"
- **Citation:** PLDI 2021; arXiv 2010.00774.
- **URL:** https://arxiv.org/abs/2010.00774
- **How read:** abstract only.
- **Technique:** Transport proofs across a type equivalence with a proof-term transformation, then decompile the terms back to tactic scripts (PUMPKIN Pi). Changing a representation then costs one equivalence proof, not a rewrite of every client proof.
- **Applicability: medium.** The Lean analogue is to state library lemmas against an interface or equivalence (`Equiv`, `Fintype.sum_equiv`), so that switching representations means re-proving one bridge only. Examples: hypercube indexed by `Fin n → Bool` versus `Fin (2^n)`, or a packed versus unpacked layout.

### 8. The mathlib Community: "The Lean Mathematical Library"
- **Citation:** CPP 2020; arXiv 1910.09336.
- **URL:** https://arxiv.org/abs/1910.09336
- **How read:** abstract only.
- **Technique:** The abstract names an extensive structure hierarchy, mixed small- and large-scale automation, and distributed organization. The concrete rules are in sources 9–13.
- **Applicability: low** on its own.

---

## B. Mathlib design conventions

### 9. Mathematics in Lean, Chapter "Hierarchies"
- **URL:** https://leanprover-community.github.io/mathematics_in_lean/C08_Hierarchies.html
- **How read:** docs page.
- **Techniques:**
  - **Every class in `extends` must mention every type parameter.** Otherwise you get a "trap" instance with an unconstrained parameter. This is why the ring is a parameter of `Module` rather than an `extends` parent.
  - **Forgetful inheritance:** going from a rich structure to a poor one must forget data, not define it. Add data fields with defaults plus proof fields, so that diamonds are definitional.
  - **Bundled morphisms** with a `FooClass` that extends `DFunLike`. Use `outParam` for the codomain. State lemmas once against the class.
  - **Morphism predicates are not classes**, because instance search would need higher-order unification.
  - Subobjects use `SetLike`. Intersections are written `⊓`, not `∩`.
- **Applicability: medium.** z-lean's protocol and reduction interfaces (stage, round, oracle) should follow the `extends` and `outParam` rules. "Stage maps" that should share lemmas can use a `StageHomClass`-style class over `DFunLike`, so congruence and composition lemmas are stated once.

### 10. Mathlib naming conventions
- **URL:** https://mathlib.org/contribute/naming.html
- **How read:** docs page.
- **Techniques:**
  - Names describe the statement. Hypotheses are joined with `_of_` in order (`C_of_A_of_B`, as in `lt_of_le_of_ne`).
  - There is a symbol dictionary (`mem`, `union`, `sup`, `iUnion`, …).
  - Predicates are prefixes (`isClosed_Icc`). Use `_left`/`_right` for the side that varies, `.ext`/`.ext_iff`, and `f_inj`/`f_injective`.
  - Use `fun_` for expanded-function forms (`Continuous.fun_mul`), `map_` for morphisms applied to concrete arguments, and `_apply` for concrete morphisms applied to variables.
- **Applicability: high (for agents).** Guessable names let an agent find a lemma by constructing its name, not by searching. This matters most in a library whose clients are agents. Zook's ticket-style file names (C06, F02, …) carry no meaning. Declaration names inside them should follow this convention.

### 11. Simp guidelines ("simp" community page)
- **URL:** https://leanprover-community.github.io/extras/simp.html
- **How read:** docs page.
- **Techniques:**
  - Fix one **simp normal form** per concept, and check it with `#simp`.
  - Each simp lemma's RHS must be simpler than its LHS, and its LHS arguments must already be in simp normal form. The Batteries `simpNF` linter checks this.
  - Every non-terminal `simp` should become `simp only [...]` (generated by `simp?`), `have h : P := by simp`, or `suffices P by simpa`. Use `simpa using h` rather than `simp at h ⊢; exact h`.
  - `register_simp_attr foo` creates a custom simp set that is excluded from the default set and used as `simp [foo]`.
  - Use `@[simps]` for projections, including on new definitions whose equations hold by `rfl`.
- **Applicability: high.** A small number of domain simp sets would let one `simp [zook_stage]` replace chains of `unfold`/`rw` (309 `unfold`, 1240 `rw`). Examples: `zook_stage` (unfold stage projections), `zook_char2` (CharTwo rewrites), `hypercube` (sum splitting).

### 12. `@[simps]` (Mathlib.Tactic.Simps.Basic)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Simps/Basic.html
- **How read:** docs page.
- **Techniques:**
  - `@[simps]` generates one simp lemma per data projection of a definition whose body is a structure instance. It recurses into nested structures and can be limited to named projections with `@[simps fst snd]`.
  - `@[simps?]` prints the generated lemmas.
  - A custom projection `Foo.Simps.proj` puts generated lemmas in your preferred normal form.
  - `initialize_simps_projections Foo (toFun → apply, -bar)` renames or disables projections.
  - Compose with translation via `@[to_additive (attr := simps)]`.
- **Applicability: high.** Many of Zook's 273 trivial theorems are "projection of a concrete stage record = field" lemmas proved by `rfl`. `@[simps]` on the record definitions deletes them and keeps the simp set consistent.

### 13. Translate framework behind `to_additive` / `to_dual` (Mathlib.Tactic.Translate.Core)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Translate/Core.html
- **How read:** docs page.
- **Techniques:**
  - One attribute generates a translated declaration from a **name dictionary**, with options `attr :=`, `reorder :=` (cycle notation), `relevant_arg :=`, `dont_translate :=` and `rename :=`. Hints `existing`, `self` and `none` handle the cases where the target already exists, maps to itself, or gets an auxiliary name.
  - Linters (`translate.existing`, `translate.reorder`, …) check misuse.
  - The same core now serves both `to_additive` and `to_dual`, which shows the framework is reusable for new translations.
- **Applicability: low–medium.** It pays off only if Zook has systematic *parallel families* related by a renaming. Possible examples: an honest-view versus simulated-view pair, a prover versus verifier pair, or a char-2 versus general-field pair. If such families exist, a custom translation attribute generates one side. Otherwise generic parameterization (source 4) is simpler.

---

## C. Lean 4 core automation (release notes and reference manual)

### 14. `grind` overview (Lean reference manual)
- **URL:** https://lean-lang.org/doc/reference/latest/The--grind--tactic/
- **How read:** docs page.
- **Released:** Lean **v4.22.0** ("Grind is released!"). See source 18.
- **Techniques:**
  - SMT-style proof by contradiction over a shared "whiteboard". Engines: congruence closure, E-matching, constraint propagation, guided case splits, and satellite solvers (linear integer arithmetic "cutsat"/`lia`, commutative rings and fields, linear arithmetic). It produces ordinary proof terms.
  - The standard library is already `@[grind]`-annotated.
  - Not for combinatorial explosion. For Boolean or bit-level problems, use `bv_decide`.
- **Applicability: high.** Congruence closure is *precisely* what "two stage functions agree because their inputs agree" bridges need. `lia` covers the `omega` workload. Zook has zero `grind` uses today.

### 15. `grind` library annotation (v4.35.0 reference copy)
- **URL:** https://lean-lang.org/doc/reference/4.35.0/The--grind--tactic/Annotating-Libraries-for--grind/
- **How read:** docs page, v4.35.0 copy.
- **Techniques:**
  - **Annotate conservatively**: only when `grind` should *always* instantiate the lemma once its pattern matches.
  - Modifiers: `@[grind =]` (rewrite left to right), `@[grind _=_]` (both directions), `@[grind →]` (forward from hypotheses), `@[grind ←]` (backward from the conclusion), `@[grind <=]`.
  - Most `@[simp]` lemmas should also get `@[grind =]`, **except** those whose RHS introduces an `if`. Annotate the single `if`-introducing lemma instead, or use positive and negative conditional versions.
  - Use **multi-patterns** for transitivity-style rules: `grind_pattern Rtrans => R x y, R y z`.
  - `where` constraints limit instantiation: `guard e`, `check e`, `x =/= t`, `size x < n`, `depth x < n`, `is_ground`, `gen < n`, `max_insts < n`.
  - Debug with `set_option trace.grind.ematch.instance true`.
- **Applicability: high.** A z-lean `grind` annotation layer has two parts:
  - `@[grind =]` on stage projection equations and on Fin/index normalization lemmas.
  - `grind_pattern` multi-patterns on "agree on inputs → agree on outputs" lemmas.

  This could replace most congruence bridges and index side conditions with `grind`.

### 16. `grind` E-matching (v4.35.0 reference copy)
- **URL:** https://lean-lang.org/doc/reference/4.35.0/The--grind--tactic/E___matching/
- **How read:** docs page, v4.35.0 copy.
- **Techniques:**
  - Pattern modifiers `=`, `=_`, `_=_`, `→`, `←`, `⇒`, `⇐`, `←=`, `funCC` (function-valued congruence closure) and `ext` (extensionality, applied to disequalities).
  - `grind!` uses minimal subexpressions as patterns. `grind?` / `grind!?` print the chosen patterns.
  - **`#grind_lint check`** finds problematic patterns.
  - Patterns that are too strict never fire, and patterns that are too general are slow. Use `where f =/= …` to cut instantiation chains.
- **Applicability: high.** `funCC` and `ext` matter for Zook. Stage functions are function-valued, and "two stages agree" goals are function equalities, so `@[grind ext]` on the stage extensionality lemma turns them into pointwise goals that congruence closure can finish.

### 17. `grind` ring and field solver
- **URL:** https://lean-lang.org/doc/reference/latest/The--grind--tactic/Algebraic-Solver-_LPAR_Commutative-Rings___-Fields_RPAR_/
- **How read:** docs page.
- **Techniques:**
  - A Gröbner-basis ring solver over `Lean.Grind.{CommRing, Field, IsCharP, NoNatZeroDivisors, …}`. It self-configures from whichever instances are available.
  - **Characteristic comes from an `IsCharP` instance**, and the solver infers it if it sees `n = 0` for a numeral `n`.
  - In fields, `a / b` becomes `a * b⁻¹`, and `p ≠ 0` becomes `p * p⁻¹ = 1`.
  - Options `grind (ringSteps := n)` and `grind -ring`.
- **Applicability: high for char-2 identities.** With an `IsCharP F 2` instance on GF(2^128), `grind` should discharge `a + a = 0`, `-a = a` and `(a+b)^2 = a^2 + b^2` style goals inside larger goals. Whether Mathlib's `CharP F 2` automatically yields the `Lean.Grind.IsCharP` instance has **not** been verified here. Test it in a scratch file first.

### 18. Lean v4.22.0 release notes
- **URL:** https://lean-lang.org/doc/reference/latest/releases/v4.22.0/
- **How read:** release notes.
- **Facts:**
  - "Grind is released!", with stdlib annotations; `grind` "ships theory-specific solvers, including cutsat (superseding `omega`, with model construction)".
  - The module system becomes available experimentally. `private` is the default visibility in `module`s.
- **Applicability: high.** It dates the tools: everything in sources 14–17 is available on 4.35.

### 19. Lean v4.12.0, v4.14.0 and v4.15.0 release notes (`bv_decide`, `decide +kernel`, configuration syntax)
- **URLs:**
  - https://lean-lang.org/doc/reference/latest/releases/v4.12.0/
  - https://lean-lang.org/doc/reference/latest/releases/v4.14.0/
  - https://lean-lang.org/doc/reference/latest/releases/v4.15.0/
- **How read:** release notes.
- **Facts:**
  - **v4.12.0** introduces `bv_decide` for `BitVec`/`Bool`. Its proofs use `Lean.ofReduceBool`.
  - **v4.14.0** adds `decide!` (kernel reduction), the `simp +contextual (maxSteps := 22)` configuration syntax, and `attribute [simp ←]`.
  - **v4.15.0** (#6016) replaces `decide!` with **`decide +kernel`** and unifies `decide`/`native_decide` behind one backend with configuration options.
- **Applicability: medium.** Use `decide +kernel` for closed facts about concrete parameter lists (profile sizes, round counts, small `Fin` tables). It is kernel-checked and adds no axiom, unlike `native_decide` and `bv_decide`, which put the compiler in the trusted base (`Lean.ofReduceBool`). Under the brainstorm rules, `native_decide` and `bv_decide` count against a technique.

### 20. Lean v4.20.0, v4.28.0, v4.33.0 and v4.35.0 release notes (`try?`, user `grind` attributes, `lake shake`, linters)
- **URLs:**
  - https://lean-lang.org/doc/reference/latest/releases/v4.20.0/
  - https://lean-lang.org/doc/reference/latest/releases/v4.28.0/
  - https://lean-lang.org/doc/reference/latest/releases/v4.33.0/
  - https://lean-lang.org/doc/reference/latest/releases/v4.35.0/
- **How read:** release notes. The v4.35.0 page was read up to character 100k of about 104k.
- **Facts:**
  - **v4.20.0:** `try?` is extensible through `evalAndSuggest` handlers (#7831). The introduction version of `try?` was not found.
  - **v4.28.0:**
    - **user-defined `grind` attributes** (#11765).
    - `[grind norm]` and `[grind unfold]` (#11776).
    - `grind +locals` (#11946) and `simp/simp_all/dsimp +locals` (#11947).
    - **`lake shake` built into Lake** (#11921).
    - The `try?` atomic step runs three `grind` variants in parallel.
  - **v4.33.0:**
    - `autoTry.onSorry` / `autoTry.onUnsolvedGoal` options (default off) run `try?` automatically and replace `sorry` with a suggestion (#13830).
    - `unusedVariables` offers an underscore rename.
    - A linter flags `open` statements that do not open every matching namespace.
  - **v4.35.0:**
    - `grind` **homomorphisms translate `BitVec`, `Fin` and fixed-width integers into `Nat`/`Int` arithmetic**, on by default and disabled with `grind -hom` (#14727).
    - `lia` and `grobner` take inline fact lists (#15116).
    - A kernel-timeout fix for `grind` proofs (#14770).
    - The `deprecated` linter offers a clickable fix, and warns when the replacement is itself deprecated (#14816).
    - A `constructor` ambiguity warning, and a `rwa` linter.
    - **`lake lint --code-quality`** reports linter-recorded metrics (#14748, #14933).
    - `Decidable` is now a structure over `Bool`, which makes `decide` faster.
- **Applicability: high.**
  - User-defined `grind` attributes (4.28) let z-lean ship a *named* `grind` set (for example `zook_grind`) that clients opt into, the analogue of `register_simp_attr`.
  - Fin→Nat homomorphisms (4.35) target Zook's Fin and index arithmetic directly.
  - `autoTry.onSorry` is a ready-made agent hook.

### 21. Lean tactic reference (`simp?`, `simp_all`, `simpa`, `grind?`, `exact?`, `apply?`, `rw?`, `lia`, `bv_decide`)
- **URL:** https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/
- **How read:** docs page, all three parts.
- **Techniques:**
  - `simp?` reports an equivalent `simp only`. `grind?` reports an equivalent `grind only`, which "helps reduce the size of `grind` theorem sets in a local invocation".
  - `simp_all` is a stronger `simp [*] at *`. `simpa … using e` is the finishing form.
  - `rw?` "should not be left in proofs". `exact?` and `apply?` close side conditions with `solve_by_elim`.
  - `lia` handles linear integer equalities, inequalities, disequalities and divisibility (`d ∣ p`), with `liaSteps` limits.
- **Applicability: high (workflow).** Commit only the `simp only` / `grind only` forms that the `?` variants print. This makes proofs robust to simp-set churn and keeps them cheap to replay.

### 22. Module system (Lean reference, "Source Files and Modules")
- **URL:** https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/
- **How read:** docs page. Version history comes from the v4.22.0 notes (source 18).
- **Techniques:**
  - `module` header. Names are private by default and become public inside a `public section`. **Definition bodies stay private unless marked `@[expose]`. Theorem proofs are always private.** A public type may mention only public names.
  - `public import` re-exports; `import all` imports the private scope; `meta import` is for metaprograms.
  - Stated benefits:
    - Changes to proofs, comments or docstrings do not trigger downstream rebuilds.
    - Clients cannot depend on unfolding internals.
    - Less accidental unfolding means faster elaboration.
- **Applicability: high (library API discipline).** Put z-lean in `module`s with `@[expose]` only on definitions whose unfolding is part of the contract. This enforces "use the API lemmas, do not `unfold`" mechanically. It removes a whole class of fragile `unfold` proofs (309 in Zook) and gives agents a smaller, stable surface.

### 23. `omega` (Lean.Elab.Tactic.Omega.Frontend)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Omega/Frontend.html
- **How read:** docs page.
- **Technique:**
  - `omega` decides linear `Int`/`Nat` arithmetic, with `/` and `%` by numeral constants. It pushes casts inward, adds `0 ≤ ↑x` for each `Nat` atom, and case-splits on `Nat` subtraction and on disjunctions lazily.
  - Non-linear terms (`2^k * i`) are atoms, so the facts relating them must be supplied by hand.
- **Applicability: high but already used (957 calls).** The shrink opportunity is the `have` statements that feed `omega` facts about non-linear atoms such as `2^(k+1) = 2 * 2^k` or `i.val < 2^k`. Move those into `@[grind]` / simp lemmas, or into one `zook_index` macro that adds the standard facts and calls `omega`.

### 24. Interactive Bitvector Reasoning using Verified Bit-Blasting (`bv_decide`)
- **Citation:** Böving, Bhat, Cicolini, Keizer, Frenot, Mohamed, Stefanesco, Khan, Clune, Barrett, Grosser. PACMPL 9 (OOPSLA2), 2025.
- **URLs:**
  - https://theory.stanford.edu/~barrett/pubs/BBC+25-abstract.html
  - API doc: https://lean-lang.org/doc/api/Lean/Elab/Tactic/BVDecide.html
- **How read:** abstract and API doc.
- **Techniques:**
  - Reflection with a verified LRAT checker: CaDiCaL finds the proof, and Lean checks the certificate.
  - `bv_check` replays a stored LRAT file. `bv_decide?` converts a `bv_decide` call into `bv_check`.
  - "Adds the result of the compiled check as an axiom, thus adding the Lean compiler to the trusted code base."
- **Applicability: low.** GF(2^128) carry-less arithmetic *could* be phrased over `BitVec 128`. However, the compiler-in-TCB axiom counts against the technique under the brainstorm rules, and Zook's obligations are algebraic, not bit-level.

---

## D. Mathlib tactics and extension points

### 25. `gcongr` (Mathlib.Tactic.GCongr.Core)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/GCongr/Core.html
- **How read:** docs page.
- **Techniques:**
  - Reduces `f a₁ … ≤ f b₁ …` to relations between the arguments that differ.
  - Tag monotonicity lemmas `@[gcongr]`. The conclusion must relate `f x₁ y z₁` to `f x₂ y z₂` with the varying pairs as free variables.
  - Side goals go to `gcongr_discharger` (`positivity`, extensible). Main goals are closed from hypotheses, which `@[gcongr_forward]` extends.
  - The pattern `gcongr x ^ 2 * ?_ + 5` limits depth. `gcongr with i hi` names binders, for example inside `∑`.
- **Applicability: high for ENNReal and probability chains.** Union-bound and Schwartz–Zippel chains are monotone rewrites under `∑`, `*` and `+` in `ENNReal`. Tag the z-lean probability lemmas (`Pr` monotone in the event, bound composition) with `@[gcongr]`, and use `gcongr ?_ + ?_` in `calc` steps instead of `add_le_add (mul_le_mul …)` trees.

### 26. `bound` (Mathlib.Tactic.Bound)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Bound.html
- **How read:** docs page.
- **Technique:**
  - An Aesop wrapper that recurses through the expression structure to prove inequalities. Score-0 lemmas become `norm apply` rules.
  - Tag `@[bound]` (apply rule, scored by its hypotheses) and `@[bound_forward]` (forward rule).
  - Guesses branches for `min`/`max`, and closes leaves with `norm_num`/`linarith`.
- **Applicability: medium.** Useful for error-bound arithmetic of the form `d/|F| ≤ ε`. `gcongr` is faster when the shape is known.

### 27. `positivity` extensions (Mathlib.Tactic.Positivity.Core)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Positivity/Core.html
- **How read:** docs page.
- **Technique:**
  - `@[positivity f _ _] def evalF : PositivityExt` proves `0 < e`, `0 ≤ e` or `e ≠ 0` by returning `Strictness`, and recurses with `core`.
  - Cache caveat: do not add local hypotheses inside an extension.
- **Applicability: medium.** One extension for "field-size denominators" (`(Fintype.card F : ENNReal) ≠ 0`, `≠ ⊤`) would kill repeated side goals in every probability bound.

### 28. `linear_combination` (Mathlib.Tactic.LinearCombination)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/LinearCombination.html
- **How read:** docs page.
- **Technique:**
  - `linear_combination e₁ * h₁ + e₂ * h₂` reduces the goal minus the combination with `ring1`.
  - `(norm := ring_nf)` leaves a residual goal instead of failing. `(norm := skip)` and `abel`/`module` are alternative normalizers.
  - `(exp := n)` raises the goal to the n-th power first.
- **Applicability: medium for char-2.** In char 2, follow the call with `(norm := ring_nf)` and then a CharTwo simp set (source 31), or use `grind` with `IsCharP` (source 17).

### 29. `polyrith` (deprecated) → `grobner`
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Polyrith.html
- **How read:** docs page.
- **Fact:** `polyrith` "relied on an external Sage server which has been shut down" and is unsupported. For polynomial goals the page points to **`grobner`**, which closes goals but gives no `linear_combination` suggestion.
- **Applicability: low.** Do not plan around `polyrith`.

### 30. `compute_degree` / `monicity` (Mathlib.Tactic.ComputeDegree)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/ComputeDegree.html
- **How read:** docs page.
- **Technique:**
  - Solves `natDegree f ≤ d`, `degree f ≤ d`, `natDegree f = d`, and `coeff f d = r` (when `d` is the degree) for *explicit* univariate polynomials. It recurses through `+ * ^ - • C X monomial` and casts.
  - `compute_degree!` adds `norm_num` and `assumption`.
  - Free variables are treated as having degree `natDegree f`.
  - **Univariate `Polynomial` only.** No `MvPolynomial` support.
- **Applicability: medium.** Covers sumcheck round-polynomial degree bounds if they are stated with univariate `Polynomial`. For multilinear or `MvPolynomial` degree bounds, z-lean needs its own `degree_le` simp/`grind` set, or a reflective tactic (source 33).

### 31. CharTwo lemmas (Mathlib.Algebra.CharP.Two)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/CharP/Two.html
- **How read:** docs page.
- **Lemmas:**
  - `CharTwo.add_self_eq_zero`, `neg_eq`, `sub_eq_add`, `add_cancel_left/right`, `add_eq_zero`, `two_eq_zero`.
  - `add_sq`, `sum_sq`, `sum_mul_self`, `add_mul_self`, `sq_inj`.
  - **Almost none are `@[simp]`.** Only `range_natCast`, `range_intCast` and `IsSelfNeg.one` are.
- **Applicability: high.** Bundle these into a local `register_simp_attr char2` set, and mirror them as `@[grind =]` in a z-lean attribute. That replaces hand-rolled char-2 rewriting with one `simp [char2]`.

### 32. BigOperators over `Fin` (Mathlib.Algebra.BigOperators.Fin)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Fin.html
- **How read:** docs page, first 100k characters.
- **Lemmas:**
  - `Fin.sum_univ_succ` and `Fin.sum_univ_castSucc` split off the first or last index. `Fin.sum_univ_succAbove` splits off any pivot.
  - `Fin.sum_cons`, `Fin.sum_snoc`, `Fin.sum_insertNth` and `Fin.add_sum_removeNth` are `@[simp]`. `Fin.sum_univ_add` splits a sum over `Fin (a+b)`.
  - `Fin.sum_univ_two` through `sum_univ_eight`.
  - `finFunctionFinEquiv : (Fin n → Fin m) ≃ Fin (m^n)`.
- **Companion:** `Finset.sum_congr` (from https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Basic.html) is not `@[simp]` or `@[gcongr]`.
- **Applicability: high.** A "hypercube" layer would provide:
  - One splitting lemma, "sum over `Fin (n+1) → Bool` = sum over the first bit of the sum over `Fin n → Bool`", via `Fin.consEquiv`-style transport plus `Fintype.sum_equiv`.
  - `gcongr`/`grind` hooks.

  This would replace per-round re-derivations. Check `Upstreaming/` first, since part of this may already exist.

### 33. Chlipala, *Certified Programming with Dependent Types*: "Proof by Reflection"
- **URL:** http://adam.chlipala.net/cpdt/html/Reflection.html
- **How read:** book chapter.
- **Technique:**
  1. Reify the goal into a syntax datatype, with a denotation function back into `Prop`.
  2. Write the decision procedure or normalizer as a function.
  3. Prove soundness **once**.
  4. The proof then becomes "apply the soundness lemma; `rfl`".

  Proof terms become linear in the input, where they would otherwise be super-linear (quadratic for `tauto`).
- **Applicability: medium.** This fits a z-lean `degree_bound` or `hypercube_sum` tactic. Reify polynomial expressions built from `eq`-polynomials, products and sums, compute a degree bound by recursion, and prove soundness once. Lean 4 needs a `MetaM` reifier (source 35). Fiat (source 4) warns that reification is where the time goes.

### 34. `norm_num` extensions (Mathlib.Tactic.NormNum.Core)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/NormNum/Core.html
- **How read:** docs page.
- **Technique:** `@[norm_num pattern] def evalFoo : NormNumExt where eval e := …` returns `IsNat`/`IsInt`/`IsRat`/`IsBool` results and recurses with `derive`. The example on the page is `evalNeg` for `-_`.
- **Applicability: low–medium.** Use it for evaluating concrete numeric expressions in security parameters, such as `2^128`, profile sizes and `log2`.

### 35. *Metaprogramming in Lean 4* (book)
- **URL:** https://leanprover-community.github.io/lean4-metaprogramming-book/
- **How read:** landing page and book structure.
- **Technique:**
  - Chapter order: Expressions → `MetaM` → Syntax → Macros → Elaboration → DSLs → Tactics.
  - Worked example: an `elab` tactic using `getMainGoal`, `withContext`, `mkFreshExprMVar`, `replaceMainGoal` and `evalTactic`.
  - The cheapest domain tactic is a `macro "zook_index" : tactic => `(tactic| (simp only [...]; omega))`.
- **Applicability: medium.** Macro-level domain tactics are nearly free and remove repeated three-line tactic blocks. Full `MetaM` tactics, such as a reifier, should be built only after a pattern repeats many times.

### 36. `fun_prop` (Mathlib.Tactic.FunProp)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/FunProp.html
- **How read:** docs page.
- **Technique:**
  - Register any function property `P (f : X → Y)` with `@[fun_prop]`.
  - Tag *lambda theorems* (identity and composition required, constant recommended), product theorems, function theorems in compositional form `P (fun x ↦ f x + g x)`, and transition theorems (the dangerous ones; `maxTransitionDepth`).
  - Debug with `trace.Meta.Tactic.fun_prop`.
- **Applicability: low–medium.** It fits properties of maps such as "is a polynomial map of degree ≤ d", or "depends only on coordinates < k" (the causal or prefix-determined property in the pilot). It needs the property to be stated as a predicate on functions and closed under composition.

### 37. `congr!` (Mathlib.Tactic.CongrExclamation)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/CongrExclamation.html
- **How read:** docs page.
- **Technique:**
  - Recursive congruence that turns `f as = g bs` into `f = g` and `as = bs`. It uses `@[congr]` lemmas, `funext`, `Subsingleton.helim` and `HEq` cleanup.
  - Depth control with `congr! n with x y`. Configuration: `closePre`, `closePost`, `transparency`, `typeEqs`, `etaExpand`.
  - It also powers `convert`.
- **Applicability: high for congruence bridges.** A bridge such as "`stageA obs = stageB obs'` given `ObsAgree obs obs'`" is often `congr! 2` plus a single pointwise lemma. Combined with an `@[congr]` lemma for the stage combinator, most bridges collapse to one line.

### 38. Aesop
- **Citation:** Limperg and From, "Aesop: White-Box Best-First Proof Search for Lean", CPP 2023.
- **URLs:**
  - https://research.vu.nl/en/publications/aesop-white-box-best-first-proof-search-for-lean/
  - Tool: https://github.com/leanprover-community/aesop
- **How read:** abstract page and README.
- **Techniques:**
  - Rule attributes `@[aesop safe|norm|unsafe 50% <builder>]`, with builders `apply`, `forward`, `destruct`, `cases`, `constructors`, `simp` and `unfold`.
  - **Named rule sets** via `declare_aesop_rule_sets [Zook.WF] (default := false)`, used as `aesop (rule_sets := [Zook.WF])`.
  - **`aesop?`** emits a tactic script, which may need edits.
  - Profiling with `trace.aesop.stats`.
- **Applicability: medium.** A good fit for well-formedness side goals: index in range, membership in a support or domain, `Nonempty`, and structural facts like "this stage is causal". It is a poor fit for equational goals, where `grind` and `simp` are better. Zook uses Aesop 10 times.

---

## E. Hammers and search-based automation

### 39. LeanHammer: Zhu, Clune, Avigad, Jiang, Welleck, "Premise Selection for a Lean Hammer"
- **URL:** https://arxiv.org/abs/2506.07477
- **How read:** abstract only.
- **Technique:** A neural premise selector (LeanPremise), combined with translation to ATPs and proof reconstruction, gives the "first end-to-end domain-general hammer" for Lean. It adapts to user-defined local lemmas, and solves 21% more goals than other premise selectors.
- **Applicability: medium (discovery tool).** Useful to find *which* library lemmas close a goal. The found proof should then be committed as `simp only`/`grind only`.

### 40. Lean-auto: Qian, Clune, Barrett, Avigad, "Lean-auto: An Interface between Lean 4 and Automated Theorem Provers"
- **URLs:**
  - https://arxiv.org/abs/2505.14929 (CAV 2025)
  - https://github.com/leanprover-community/lean-auto
- **How read:** abstract and README.
- **Technique:**
  - Monomorphizes dependent type theory into HOL. Syntax: `auto [hints] u[unfold] d[defeq]`.
  - Backends: Duper (native, with reconstruction), and SMT (Z3/cvc5) and TPTP (Zipperposition, E, Vampire) **without** proof reconstruction.
- **Applicability: low–medium.** The SMT and TPTP paths add trust, so treat them as oracles only. The Duper path is sound.

### 41. Duper
- **URL:** https://github.com/leanprover-community/duper
- **How read:** README.
- **Technique:** A superposition prover with proof reconstruction: `duper [facts]`. It has **no relevance filter**, so supply minimal fact sets. `duper?` gives a portfolio-pinned call.
- **Applicability: low.** First-order glue only. Zook goals are mostly arithmetic and equational, where `grind` dominates.

### 42. lean-smt
- **URL:** https://github.com/ufmg-smite/lean-smt
- **How read:** README.
- **Technique:**
  - `smt [h₁, h₂]` sends the goal to cvc5 and replays the cvc5 proof in Lean. Holes appear as goals.
  - `smt +mono` monomorphizes via lean-auto.
  - Theories: uninterpreted functions, linear integer and real arithmetic. Bitvectors are experimental. Status: beta.
- **Applicability: low.** It overlaps with `grind`, which is in core.

### 43. Canonical: Norman and Avigad, "Canonical for Automated Theorem Proving in Lean"
- **URL:** https://arxiv.org/abs/2504.06239
- **How read:** abstract only.
- **Technique:** Type-inhabitation search in dependent type theory, including structural recursion over indexed inductive types and definitional equality. It solves 84% of Natural Number Game problems in 51 s.
- **Applicability: low.** Possibly useful for small dependent-type glue terms, such as casts between `Fin` index types.

---

## F. AI provers and agent-facing library design

### 44. Lean Copilot: Song, Yang, Anandkumar
- **URL:** https://arxiv.org/abs/2404.12534 (NeuS 2025)
- **How read:** abstract only.
- **Finding:** Native LLM inference in Lean for step suggestion, proof completion and premise selection. On *Mathematics in Lean* it automates 74.2% of proof steps against 40.1% for `aesop`, and needs 2.08 manual steps against 3.86.
- **Applicability: low** (a tool, not a library design rule).

### 45. LeanDojo / ReProver: Yang et al.
- **URL:** https://arxiv.org/abs/2306.15626 (NeurIPS 2023 Datasets and Benchmarks)
- **How read:** abstract only.
- **Finding:** Premise annotation plus retrieval-augmented proving beats non-retrieval baselines and GPT-4. The `novel_premises` split (premises unseen in training) is the hard case.
- **Applicability: medium.** Library lemmas are retrieved by statement and name. Good names and docstrings, and one canonical form per concept, improve retrieval.

### 46. DeepSeek-Prover-V2: Ren et al.
- **URL:** https://arxiv.org/abs/2504.21801
- **How read:** abstract only.
- **Finding:** Recursive **subgoal decomposition**. A general model splits a theorem into subgoals, the subgoal proofs are combined, and RL trains on the result. 88.9% on miniF2F-test, 49/658 on PutnamBench.
- **Applicability: medium.** Decomposition works best when the library offers named intermediate lemmas whose statements match natural subgoals, such as "round i sound", "fold preserves distance" and "simulator round equal".

### 47. Kimina-Prover Preview: Wang et al.
- **URL:** https://arxiv.org/abs/2504.11354
- **How read:** abstract only.
- **Finding:** An RL-trained "formal reasoning pattern" with iterative refinement. 80.7% on miniF2F at pass@8192.
- **Applicability: low.**

### 48. Goedel-Prover-V2: Lin et al.
- **URL:** https://arxiv.org/abs/2508.03613
- **How read:** abstract only.
- **Finding:** Scaffolded synthetic data, **verifier-guided self-correction** using Lean compiler feedback, and model averaging. The 32B model reaches 90.4% on miniF2F with self-correction, and solves 86 PutnamBench problems.
- **Applicability: low–medium.** Self-correction depends on compiler errors being informative. Small lemmas with explicit statements give localized errors.

### 49. Seed-Prover: Chen et al.
- **URL:** https://arxiv.org/abs/2507.23726
- **How read:** abstract only.
- **Finding:** **Lemma-style whole-proof generation**, with iterative refinement from Lean feedback, proved lemmas and self-summaries. 78.1% of past IMO problems, over 50% of PutnamBench, and 5/6 at IMO 2025.
- **Applicability: medium.** It is evidence that agents perform better when the proof is structured as reusable proved lemmas, not monoliths.

### 50. AlphaProof: Hubert et al., "Olympiad-Level Formal Mathematical Reasoning with Reinforcement Learning"
- **Citation:** Nature, 2025.
- **URL:** https://research.google/pubs/olympiad-level-formal-mathematical-reasoning-with-reinforcement-learning/
- **How read:** abstract only. The nature.com page redirected to a login.
- **Finding:** AlphaZero-style RL over auto-formalized problems in Lean, plus test-time RL on generated variants. Silver-medal level at IMO 2024 together with AlphaGeometry 2.
- **Applicability: low.**

### 51. Aristotle: Achim et al., "Aristotle: IMO-level Automated Theorem Proving"
- **URL:** https://arxiv.org/abs/2510.01346
- **How read:** abstract only. The page does not name Harmonic; the Harmonic link comes from source 61.
- **Finding:** Lean proof search combined with **informal reasoning that generates and formalizes lemmas**, plus a geometry solver. Gold-medal-equivalent on IMO 2025.
- **Applicability: low–medium.** Same lesson as source 49: lemma-level structure.

### 52. LeanAgent: Kumarappan et al.
- **URL:** https://arxiv.org/abs/2410.06209
- **How read:** abstract only.
- **Finding:** Lifelong learning across 23 repositories with curriculum ordering and a dynamic premise database. It proved 155 previously unproved theorems.
- **Applicability: low.**

### 53. LEGO-Prover: Wang et al., "Neural Theorem Proving with Growing Libraries"
- **URL:** https://arxiv.org/abs/2310.00656
- **How read:** abstract only.
- **Finding:** A **growing skill library** of verified lemmas that are retrieved, reused and evolved. miniF2F-valid rose from 48.0% to 57.0%. New skills raised success from 47.1% to 50.4% in ablation, and more than 20k skills were generated.
- **Applicability: medium.** This supports z-lean as a curated skill library. The ablation shows that reuse helps measurably.

### 54. VeriSoftBench: Xin, Chen, Durrett, Dillig, "Repository-Scale Formal Verification Benchmarks for Lean"
- **URL:** https://arxiv.org/abs/2602.18307 (COLM 2026)
- **How read:** abstract only.
- **Findings:**
  - Provers tuned for Mathlib "transfer poorly" to repository-centric verification.
  - "Success is strongly correlated with transitive repository dependence." Large, multi-hop dependency closures are solved less often.
  - Giving the agent **only the dependency closure** beats exposing the whole repository.
- **Applicability: high (agent design).** Two consequences:
  1. Keep the transitive dependency depth of each obligation shallow, with flat lemma layers.
  2. Agent context packets should be the compiled dependency closure of the target. Zook's `worker-packets/` already moves in this direction.

### 55. VeriBase: Zhang, Li, Chen, Zhou, Xie, Yao, "Automated Construction of Theorem Libraries for Software Verification"
- **URL:** https://arxiv.org/abs/2611.01743
- **How read:** abstract only.
- **Finding:** Prove seed tasks, **generalize code together with its dependent theorems into "declaration families"**, and harvest them into shared interfaces. A general library built from 4,191 programs raises task success by up to 17.0% and cuts proof time by up to 21.4%.
- **Applicability: high.** This is direct evidence for the z-lean thesis. Generalize the definition and its lemmas *together*, as a family, rather than lemmas alone.

### 56. Vero (Berkeley RDI): "Can AI agents build formally verified software repositories?"
- **URL:** https://rdi.berkeley.edu/blog/vero
- **How read:** blog post.
- **Findings:**
  - Helper theorems make up a **median 73.6%** of proof lines in full solves.
  - In 80/82 full solves, one helper supports at least two specifications. In 65/82, at least five.
  - Specifications with no helper chain pass at **83.9%**, against **50.6% at helper-chain depth ≥4**.
  - Agents that swapped in a simpler, more provable implementation closed 250/250 specifications, against 201 without the swap.
  - Failure mode: agents commit to a definition early and do not revisit it when a proof stalls.
- **Applicability: high.** Concrete design targets for z-lean:
  - Keep helper chains at depth ≤3.
  - Make helpers broadly reused.
  - Allow agents to change *definitions* toward provable forms, not just proofs.

### 57. APE-Bench: Xin, Li, Jin, Fleuriot, Li, "Evaluating Automated Proof Engineering for Formal Math Libraries"
- **URL:** https://arxiv.org/abs/2504.19110
- **How read:** abstract only.
- **Technique:** Tasks are taken from real Mathlib commit histories and checked by both compilation and semantic requirements (APE-Harness). The benchmark compares Claude Code, Codex CLI and a custom agent. The abstract gives no numbers.
- **Applicability: low–medium.** The method is useful: evaluate z-lean changes by replaying them as agent tasks.

---

## G. Verified cryptography and ZK projects

### 58. ArkLib (Verified-zkEVM)
- **URL:** https://github.com/Verified-zkEVM/ArkLib
- **How read:** README.
- **Techniques:**
  - Interactive oracle reductions (IORs) between relations.
  - **Sequential composition** of reductions with compatible relations, which preserves security under composition theorems.
  - **Lifting** a reduction into a larger context ("virtual" oracle reductions).
  - Plonk is built from zero-check and permutation-check sub-protocols.
  - Dependencies: VCVio (oracle computations, probability) and CompPoly.
  - A newer `Interactive` layer, based on interaction trees, replaces the legacy `OracleReduction` layer.
- **Applicability: high.** It is the closest prior art for z-lean. *Prove composition and lifting once* means every per-stage soundness and simulator bridge becomes an instance. Check overlap with z-lean before duplicating.

### 59. Clean (zkSecurity), "Clean" series
- **URL:** https://blog.zksecurity.xyz/posts/clean/
- **How read:** blog post.
- **Techniques:**
  - Each gadget is a `FormalCircuit` with `assumptions` and `spec` fields, and is proved sound and complete **once**.
  - When a gadget is used as a subcircuit, **its constraints are replaced by its spec**, which gives compositional proofs ("divide et impera").
  - Definitions, specifications and proofs are co-located. Field-size hypotheses are made explicit.
- **Applicability: high.** Same pattern for Zook stages. Each stage exports `(assumptions, spec)`, and the composed protocol's proof uses only the specs, never stage internals. The module system (source 22) can enforce this.

### 60. CertiPlonk (Nethermind)
- **URL:** https://www.nethermind.io/blog/formally-verifying-zero-knowledge-circuits-introducing-certiplonk
- **How read:** blog post.
- **Technique:** Extract Plonky3 AIR constraints into a Lean model. A custom tactic sends finite-field goals to **cvc5's finite-field theory** and reconstructs the Gröbner-basis reduction in Lean.
- **Applicability: low–medium.** It shows that Gröbner reconstruction works for field goals. In core Lean 4.35, `grind`'s ring solver and `grobner` play this role without an external solver.

### 61. Klaus, Conejero, Tolmach: "A Rust-to-Lean Verification Pipeline with AI Provers: An Experience Report"
- **URL:** https://arxiv.org/abs/2605.30106 (AIMACS at CAV 2026)
- **How read:** abstract only.
- **Findings:**
  - Aeneas/Hax extraction, with ArkLib and CompPoly as specification libraries and Aristotle and Aleph as AI provers, applied to Plonky3 and RISC Zero.
  - Lessons from the abstract: the kernel is the trust boundary for AI output, Lean toolchain drift across tools is a problem, extraction has limits, and missing lemmas and tactic gaps were recorded.
- **Applicability: medium.** Toolchain drift across ArkLib, CompPoly and VCVio is a real cost for z-lean consumers. Pin versions and keep the dependency surface small.

---

## H. Dead-code, import and quality tooling

### 62. `lake shake` (imports)
- **URLs:**
  - Lean v4.28.0 release notes, #11921 (https://lean-lang.org/doc/reference/latest/releases/v4.28.0/)
  - Zulip thread: https://leanprover-community.github.io/archive/stream/287929-mathlib4/topic/shake.html
- **How read:** release notes and Zulip archive.
- **Technique:**
  - `lake shake` is a built-in Lake command since v4.28.0, replacing `lake exe shake`. Kim Morrison's preferred flags: `lake shake --add-public --keep-implied --keep-prefix`, with `--fix` to apply.
  - Caveats: it can remove `meta import`s needed by simp sets registered through `initialize` (Lean#12375 addresses this), and it ignores notation and tactics. Review its output.
- **Applicability: medium.** Run it on z-lean to minimize imports. This also shortens agent context, because fewer transitive modules are involved.

### 63. `#show_unused` (Batteries.Tactic.ShowUnused) and unused-declaration scripts
- **URLs:**
  - https://www.dorais.org/lean4-parser/doc/Batteries/Tactic/ShowUnused.html
  - Zulip "how to get unused declarations?" (Oct 2025): https://leanprover-community.github.io/archive/stream/113488-general/topic/how.20to.20get.20unused.20declarations.3F.html
- **How read:** doc mirror and Zulip archive.
- **Technique:**
  - `#show_unused decl₁ decl₂` highlights every declaration *in the current file* not involved in defining the named roots.
  - Project-wide, use `Lean.Name.transitivelyUsedConstants` from the capstone roots and diff against all project declarations. The flt-regular `unseen.lean` script and `import-graph` contain similar code.
- **Applicability: high.** Run a reachability pass from `corollary_profileAll` (and the z-lean public API) as a hard gate. This is also the "used through the compiled dependency graph" check that the brainstorm rules require. The Lean 3 `#list_unused_decls` and `@[main_declaration]` tools have no Lean 4 port. Do not cite them as current.

### 64. Linters: `linter.unusedTactic` (Mathlib), `unusedVariables` (core), and `lake lint --code-quality` (v4.35)
- **URLs:**
  - https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Tactic/Linter/UnusedTactic.lean
  - v4.33.0 and v4.35.0 release notes (source 20)
- **How read:** source file and release notes.
- **Technique:**
  - `linter.unusedTactic` flags tactics that leave the goal unchanged. It is related to `unreachableTactic`.
  - `unusedVariables` now offers an underscore rename (v4.33).
  - `lake lint --code-quality` reports metrics that linters record during elaboration (v4.35). The `rwa` linter flags cases where `rw` suffices.
- **Applicability: medium.** These are cheap mechanical shrinkage passes. Enable them in z-lean CI.

---

## Ranked: the 12 most actionable techniques for a Lean 4.35 IOP-proof library

The ranking weighs (i) how often the target obligation class occurs in Zook (tactic counts above), (ii) savings for the *next* client protocol, (iii) auditability, and (iv) trust cost (no new axioms).

1. **Prove once per distinct algorithm, over parameters; instantiate by computation.**
   - Sources: Fiat (4), Matichuk/Klein (2, 3), VeriBase (55).
   - Replace the parallel per-profile files (V04 / V04All, H04 / H04All) with one theorem over an arbitrary size list. Discharge concrete instances with `decide +kernel` (v4.15; no axiom).
   - Keep statements "idealised" (few distinct definitions), since proof size is about quadratic in statement size.
2. **Compositional stage specs: export `(assumptions, spec)` per stage and prove composition and lifting once.**
   - Sources: Clean (59), ArkLib (58), seL4 co-generation (3).
   - Downstream proofs consume only specs. Enforce this with the `module` system: proofs always private, `@[expose]` only on contract definitions (22, v4.22+).
3. **A z-lean `grind` layer, built conservatively.**
   - Sources: 15, 16, 18, 20.
   - Add `@[grind =]` on simp-normal stage equations, `@[grind ext]` on stage extensionality, and `grind_pattern … where guard …` multi-patterns for "inputs agree → outputs agree".
   - Ship it as a user-defined `grind` attribute (v4.28), and audit it with `#grind_lint check` and `trace.grind.ematch.instance`.
   - Targets: congruence bridges, glue.
4. **`grind` for Fin and index arithmetic** (lia plus v4.35 Fin/BitVec→Nat homomorphisms), and a `zook_index` macro (source 35) that adds the standard non-linear facts (`2^(k+1) = 2*2^k`, `i.val < 2^k`) before `omega` or `grind`. This targets the 957 `omega` calls and the `have` statements that feed them.
5. **`@[simps]` on every stage and record definition, plus domain simp sets** (`register_simp_attr`; sources 11, 12). This deletes rfl projection lemmas (part of the 273 trivial theorems) and replaces `unfold`/`rw` chains. Enforce simp normal form with `simpNF`.
6. **A characteristic-2 automation pack.**
   - Bundle `CharTwo.add_self_eq_zero`, `neg_eq`, `sub_eq_add`, `add_sq` and `sum_sq` (31) into a simp set and `grind =` annotations.
   - Provide a `Lean.Grind.IsCharP F 2` instance, so `grind`'s ring solver (17) handles char-2 identities.
   - Fall back on `linear_combination (norm := ring_nf)` (28).
   - Verify the CharP-to-IsCharP bridge first.
7. **`gcongr` plus `positivity` extensions for ENNReal probability chains** (25, 27).
   - Tag union-bound and Schwartz–Zippel monotonicity lemmas `@[gcongr]`.
   - Add one positivity extension for `card F ≠ 0` / `≠ ⊤`.
   - Write bounds as `calc` steps with `gcongr ?_ + ?_`.
8. **`congr!` with `@[congr]` lemmas for stage combinators** (37). This turns most "two stage functions agree" bridges into `congr! n with …` plus one pointwise lemma. Complements item 3.
9. **A hypercube-sum layer.** One splitting and transport lemma (`Fin.sum_univ_succ`, `Fin.sum_cons`, `Fintype.sum_equiv`, `Finset.sum_congr`; source 32) tagged for `simp`/`gcongr`/`grind`. Escalate to a reflective `degree_bound` / `hypercube_sum` tactic (33) only if the pattern recurs more than about 20 times. `compute_degree` covers univariate cases only (30).
10. **Agent-shaped library geometry** (54, 56, 53, 10).
    - Keep helper-chain depth ≤3: Vero reports pass rates of 83.9% at depth 0 against 50.6% at depth ≥4.
    - Make broadly reused helpers.
    - Use Mathlib-convention names (`C_of_A_of_B`).
    - Give agents dependency-closure context packets, not the whole repository.
    - Let agents change definitions, not only proofs.
11. **Reachability-based dead-code gate.** Use `Lean.Name.transitivelyUsedConstants` from the capstone and public API roots, plus `#show_unused` per file (63), `lake shake --fix` (62), `linter.unusedTactic`, the `rwa` linter and `lake lint --code-quality` (64). Make it a CI gate so deleted glue stays deleted.
12. **Suggestion-to-script workflow.**
    - Use `simp?` → `simp only`, `grind?` → `grind only`, `aesop?` and `try?` (21, 38). With `autoTry.onSorry` (v4.33), agents get a free first attempt.
    - Use hammers (LeanHammer, Duper; 39, 41) only for discovery, and commit the reconstructed `only` form.
    - Never commit SMT/TPTP oracle results (40) or `native_decide`/`bv_decide` (19, 24), since these enlarge the trusted base.
