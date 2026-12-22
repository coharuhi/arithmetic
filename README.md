# Arithmetic · Lean reference

[Open the generated HTML](https://raw.githack.com/coharuhi/arithmetic/docs/index.html) · [Download for offline use](https://raw.githubusercontent.com/coharuhi/arithmetic/docs/index.html)

Generated from [a8e72b29bd](https://github.com/coharuhi/arithmetic/tree/a8e72b29bdf7a88dd0d267f8366deff57c265aee) after verification.

## Adjacent collapse for bounded induction

### [adjacentCollapse](https://github.com/coharuhi/arithmetic/blob/a8e72b29bdf7a88dd0d267f8366deff57c265aee/lean/FiniteBasis/Statements.lean#L12-L21)

```lean
theorem adjacentCollapse (r : Nat) (positive : 0 < r)
    (entails : ∀ (M : Type) [Ar M], PrenexInduction M r → PrenexInduction M (r+1)) :
    ∀ (M : Type) [Ar M], PrenexInduction M r ↔ BoundedInduction M
```

### [firstLevel](https://github.com/coharuhi/arithmetic/blob/a8e72b29bdf7a88dd0d267f8366deff57c265aee/lean/FiniteBasis/Statements.lean#L23-L28)

```lean
theorem firstLevel
    (entails : ∀ (M : Type) [Ar M], PrenexInduction M 1 → PrenexInduction M 2) :
    ∀ (M : Type) [Ar M], PrenexInduction M 1 ↔ BoundedInduction M
```

### [collapseAt](https://github.com/coharuhi/arithmetic/blob/a8e72b29bdf7a88dd0d267f8366deff57c265aee/lean/FiniteBasis/Statements.lean#L30-L38)

```lean
theorem collapseAt {s : Nat} {D V : Type} [Ar D]
    (h : EntailsNext (s+1)) (model : IE D (s+1)) (φ : Form V) (b : φ.bounded) :
    ∃ ψ : Form V, Prenex (s+4) ψ ∧ ∀ x : V → D, φ.sat x ↔ ψ.sat x
```

### [cutoff](https://github.com/coharuhi/arithmetic/blob/a8e72b29bdf7a88dd0d267f8366deff57c265aee/lean/FiniteBasis/Statements.lean#L40-L66)

```lean
theorem cutoff (h : FiniteBasisExists) :
    ∃ n, ∀ (M : Type) [Ar M], Fragment M (n+1) → BoundedInduction M
```

### [finiteNext](https://github.com/coharuhi/arithmetic/blob/a8e72b29bdf7a88dd0d267f8366deff57c265aee/lean/FiniteBasis/Statements.lean#L68-L71)

```lean
theorem finiteNext (h : FiniteBasisExists) : ∃ n, EntailsNext (n+1)
```

### [wilkie](https://github.com/coharuhi/arithmetic/blob/a8e72b29bdf7a88dd0d267f8366deff57c265aee/lean/FiniteBasis/Statements.lean#L73-L76)

```lean
theorem wilkie (h : FiniteBasisExists) : DescriptiveCollapse
```

### [wilkieEquality](https://github.com/coharuhi/arithmetic/blob/a8e72b29bdf7a88dd0d267f8366deff57c265aee/lean/FiniteBasis/Statements.lean#L78-L82)

```lean
theorem wilkieEquality (finite : FiniteBasisExists) :
    ∃ d : Nat, ∀ n : Nat, DeltaZero n = Level d n
```

### [noncollapse](https://github.com/coharuhi/arithmetic/blob/a8e72b29bdf7a88dd0d267f8366deff57c265aee/lean/FiniteBasis/Statements.lean#L84-L90)

```lean
theorem noncollapse (strict : ∀ d : Nat, DeltaZero 1 ≠ Level d 1) :
    ¬ FiniteBasisExists
```

### [wilkieContrapositive](https://github.com/coharuhi/arithmetic/blob/a8e72b29bdf7a88dd0d267f8366deff57c265aee/lean/FiniteBasis/Statements.lean#L92-L94)

```lean
theorem wilkieContrapositive (h : ¬ DescriptiveCollapse) : ¬ FiniteBasisExists
```
