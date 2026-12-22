# Arithmetic · Lean reference

[Open the generated HTML](https://coharuhi.github.io/arithmetic/) · [Download for offline use](https://raw.githubusercontent.com/coharuhi/arithmetic/docs/index.html)

Generated from [92e27df1b6](https://github.com/coharuhi/arithmetic/tree/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d) after verification.

## Adjacent collapse for bounded induction

### [adjacentCollapse](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Statements.lean#L12-L21)

```lean
theorem adjacentCollapse (r : Nat) (positive : 0 < r)
    (entails : ∀ (M : Type) [Ar M], PrenexInduction M r → PrenexInduction M (r+1)) :
    ∀ (M : Type) [Ar M], PrenexInduction M r ↔ BoundedInduction M
```

**Definitions**  [`Ar`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Language.lean#L8-L17) · [`PrenexInduction`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Schemes.lean#L9-L12) · [`BoundedInduction`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Syntax.lean#L154-L155)

<details><summary>Proof</summary>

```lean
:= by
  cases r with
  | zero => omega
  | succ s =>
    have e : EntailsNext (s+1) := fun M _ a =>
      prenexInductionIff.mp (entails M (prenexInductionIff.mpr a))
    exact fun M _ => prenexInductionIff.trans (adjacent e M)
```

</details>

<details><summary>Lean type and axioms</summary>

```lean
∀ (r : Nat),
  0 < r →
    (∀ (M : Type) [inst : FiniteBasis.BA.Ar M],
        FiniteBasis.BA.FO.PrenexInduction M r → FiniteBasis.BA.FO.PrenexInduction M (r + 1)) →
      ∀ (M : Type) [inst : FiniteBasis.BA.Ar M],
        FiniteBasis.BA.FO.PrenexInduction M r ↔ FiniteBasis.BA.FO.BoundedInduction M
```

**Axioms**  `propext, Classical.choice, Quot.sound`

</details>

### [firstLevel](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Statements.lean#L23-L28)

```lean
theorem firstLevel
    (entails : ∀ (M : Type) [Ar M], PrenexInduction M 1 → PrenexInduction M 2) :
    ∀ (M : Type) [Ar M], PrenexInduction M 1 ↔ BoundedInduction M
```

**Definitions**  [`Ar`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Language.lean#L8-L17) · [`PrenexInduction`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Schemes.lean#L9-L12) · [`BoundedInduction`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Syntax.lean#L154-L155)

<details><summary>Proof</summary>

```lean
:=
  adjacentCollapse 1 (by decide) entails
```

</details>

<details><summary>Lean type and axioms</summary>

```lean
(∀ (M : Type) [inst : FiniteBasis.BA.Ar M],
    FiniteBasis.BA.FO.PrenexInduction M 1 → FiniteBasis.BA.FO.PrenexInduction M 2) →
  ∀ (M : Type) [inst : FiniteBasis.BA.Ar M],
    FiniteBasis.BA.FO.PrenexInduction M 1 ↔ FiniteBasis.BA.FO.BoundedInduction M
```

**Axioms**  `propext, Classical.choice, Quot.sound`

</details>

### [collapseAt](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Statements.lean#L30-L38)

```lean
theorem collapseAt {s : Nat} {D V : Type} [Ar D]
    (h : EntailsNext (s+1)) (model : IE D (s+1)) (φ : Form V) (b : φ.bounded) :
    ∃ ψ : Form V, Prenex (s+4) ψ ∧ ∀ x : V → D, φ.sat x ↔ ψ.sat x
```

**Definitions**  [`Ar`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Language.lean#L8-L17) · [`EntailsNext`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Syntax.lean#L181-L181) · [`IE`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Language.lean#L202-L202) · [`Form`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Syntax.lean#L15-L22) · [`bounded`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Syntax.lean#L42-L48) · [`Prenex`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Wilkie.lean#L46-L51) · [`sat`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Syntax.lean#L32-L40)

<details><summary>Proof</summary>

```lean
:= by
  have vv : Vars (plain D V) id := fun i => T.var ⟨i,rfl⟩
  have nn : Names (plain D V) id := fun _ k => k
  have e := φ.eval (r:=φ.rank) ⟨b,Nat.le_refl _⟩ vv
  exact prenex (globalLevel (nextIff.mp h) model e) nn
```

</details>

<details><summary>Lean type and axioms</summary>

```lean
∀ {s : Nat} {D V : Type} [inst : FiniteBasis.BA.Ar D],
  FiniteBasis.BA.FO.EntailsNext (s + 1) →
    FiniteBasis.BA.IE D (s + 1) →
      ∀ (φ : FiniteBasis.BA.FO.Form V),
        φ.bounded → ∃ ψ, FiniteBasis.BA.FO.Prenex (s + 4) ψ ∧ ∀ (x : V → D), φ.sat x ↔ ψ.sat x
```

**Axioms**  `propext, Classical.choice, Quot.sound`

</details>

### [cutoff](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Statements.lean#L40-L66)

```lean
theorem cutoff (h : FiniteBasisExists) :
    ∃ n, ∀ (M : Type) [Ar M], Fragment M (n+1) → BoundedInduction M
```

**Definitions**  [`FiniteBasisExists`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Wilkie.lean#L13-L14) · [`Ar`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Language.lean#L8-L17) · [`Fragment`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Syntax.lean#L152-L153) · [`BoundedInduction`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Syntax.lean#L154-L155)

<details><summary>Proof</summary>

```lean
:= by
  classical
  obtain ⟨Γ,hΓ⟩ := h
  apply Classical.byContradiction
  intro bad
  have k : ∀ n : Nat, ∃ M : Model, Fragment M.D (n+1) ∧ ¬ models M.D Γ := by
    intro n
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨n,?_⟩
    intro D a f
    apply (hΓ D).mp
    exact Classical.byContradiction fun g => no ⟨⟨D,a⟩,f,g⟩
  obtain ⟨m,e⟩ := Classical.axiomOfChoice k
  obtain ⟨u,gu⟩ := unboundedFilter
  let L : Family Nat := ⟨m,u⟩
  have all : BoundedInduction L.K := by
    apply L.inductionLimit
    intro r
    exact u.mono (gu r) fun i l =>
      fragmentIff.mpr ((fragmentIff.mp (e i).1).less (by omega))
  have g := eventuallyModels L Γ ((hΓ L.K).mpr all)
  exact u.impossible (u.mono g fun i z => (e i).2 z)
```

</details>

<details><summary>Lean type and axioms</summary>

```lean
FiniteBasis.BA.FO.FiniteBasisExists →
  ∃ n,
    ∀ (M : Type) [inst : FiniteBasis.BA.Ar M],
      FiniteBasis.BA.FO.Fragment M (n + 1) → FiniteBasis.BA.FO.BoundedInduction M
```

**Axioms**  `propext, Classical.choice, Quot.sound`

</details>

### [finiteNext](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Statements.lean#L68-L71)

```lean
theorem finiteNext (h : FiniteBasisExists) : ∃ n, EntailsNext (n+1)
```

**Definitions**  [`FiniteBasisExists`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Wilkie.lean#L13-L14) · [`EntailsNext`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Syntax.lean#L181-L181)

<details><summary>Proof</summary>

```lean
:= by
  obtain ⟨n,k⟩ := cutoff h
  exact ⟨n,fun D _ e => fragmentIff.mpr (boundedIff.mp (k D e) (n+2))⟩
```

</details>

<details><summary>Lean type and axioms</summary>

```lean
FiniteBasis.BA.FO.FiniteBasisExists → ∃ n, FiniteBasis.BA.FO.EntailsNext (n + 1)
```

**Axioms**  `propext, Classical.choice, Quot.sound`

</details>

### [wilkie](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Statements.lean#L73-L76)

```lean
theorem wilkie (h : FiniteBasisExists) : DescriptiveCollapse
```

**Definitions**  [`FiniteBasisExists`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Wilkie.lean#L13-L14) · [`DescriptiveCollapse`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Wilkie.lean#L89-L93)

<details><summary>Proof</summary>

```lean
:= by
  obtain ⟨n,k⟩ := finiteNext h
  exact ⟨n+4,fun _ φ b => collapseAt k (standardModel _) φ b⟩
```

</details>

<details><summary>Lean type and axioms</summary>

```lean
FiniteBasis.BA.FO.FiniteBasisExists → FiniteBasis.BA.FO.DescriptiveCollapse
```

**Axioms**  `propext, Classical.choice, Quot.sound`

</details>

### [wilkieEquality](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Statements.lean#L78-L82)

```lean
theorem wilkieEquality (finite : FiniteBasisExists) :
    ∃ d : Nat, ∀ n : Nat, DeltaZero n = Level d n
```

**Definitions**  [`FiniteBasisExists`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Wilkie.lean#L13-L14) · [`DeltaZero`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Schemes.lean#L59-L60) · [`Level`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Schemes.lean#L62-L63)

<details><summary>Proof</summary>

```lean
:=
  classesIff.mp (wilkie finite)
```

</details>

<details><summary>Lean type and axioms</summary>

```lean
FiniteBasis.BA.FO.FiniteBasisExists →
  ∃ d, ∀ (n : Nat), FiniteBasis.BA.FO.DeltaZero n = FiniteBasis.BA.FO.Level d n
```

**Axioms**  `propext, Classical.choice, Quot.sound`

</details>

### [noncollapse](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Statements.lean#L84-L90)

```lean
theorem noncollapse (strict : ∀ d : Nat, DeltaZero 1 ≠ Level d 1) :
    ¬ FiniteBasisExists
```

**Definitions**  [`DeltaZero`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Schemes.lean#L59-L60) · [`Level`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Schemes.lean#L62-L63) · [`FiniteBasisExists`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Wilkie.lean#L13-L14)

<details><summary>Proof</summary>

```lean
:= by
  intro f
  obtain ⟨d,h⟩ := wilkieEquality f
  exact strict d (h 1)
```

</details>

<details><summary>Lean type and axioms</summary>

```lean
(∀ (d : Nat), FiniteBasis.BA.FO.DeltaZero 1 ≠ FiniteBasis.BA.FO.Level d 1) →
  ¬FiniteBasis.BA.FO.FiniteBasisExists
```

**Axioms**  `propext, Classical.choice, Quot.sound`

</details>

### [wilkieContrapositive](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Statements.lean#L92-L94)

```lean
theorem wilkieContrapositive (h : ¬ DescriptiveCollapse) : ¬ FiniteBasisExists
```

**Definitions**  [`DescriptiveCollapse`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Wilkie.lean#L89-L93) · [`FiniteBasisExists`](https://github.com/coharuhi/arithmetic/blob/92e27df1b6ec4d2bab6f9156ffd2bfe32f13534d/lean/FiniteBasis/Wilkie.lean#L13-L14)

<details><summary>Proof</summary>

```lean
:=
  fun f => h (wilkie f)
```

</details>

<details><summary>Lean type and axioms</summary>

```lean
¬FiniteBasis.BA.FO.DescriptiveCollapse → ¬FiniteBasis.BA.FO.FiniteBasisExists
```

**Axioms**  `propext, Classical.choice, Quot.sound`

</details>
