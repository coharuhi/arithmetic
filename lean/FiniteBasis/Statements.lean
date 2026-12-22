import FiniteBasis.Schemes

/-!
# Adjacent collapse for bounded induction

All main theorems of this batch are here. Entailment is semantic and ranges
over all arithmetic models. The linear-time conclusion uses the arithmetic
characterization of the hierarchy. No machine simulation is assumed or proved.
-/
namespace FiniteBasis.BA.FO

/-- Semantic adjacent entailment, for each positive level r. -/
theorem adjacentCollapse (r : Nat) (positive : 0 < r)
    (entails : ∀ (M : Type) [Ar M], PrenexInduction M r → PrenexInduction M (r+1)) :
    ∀ (M : Type) [Ar M], PrenexInduction M r ↔ BoundedInduction M := by
  cases r with
  | zero => omega
  | succ s =>
    have e : EntailsNext (s+1) := fun M _ a =>
      prenexInductionIff.mp (entails M (prenexInductionIff.mpr a))
    exact fun M _ => prenexInductionIff.trans (adjacent e M)

/-- The first step suffices. If IE₁ entails IE₂, it already gives all
bounded induction, with parameters, in every arithmetic model. -/
theorem firstLevel
    (entails : ∀ (M : Type) [Ar M], PrenexInduction M 1 → PrenexInduction M 2) :
    ∀ (M : Type) [Ar M], PrenexInduction M 1 ↔ BoundedInduction M :=
  adjacentCollapse 1 (by decide) entails

/-- At r = s + 1 the level r + 3 works in each fixed model.
The representing formula can depend on that model. -/
theorem collapseAt {s : Nat} {D V : Type} [Ar D]
    (h : EntailsNext (s+1)) (model : IE D (s+1)) (φ : Form V) (b : φ.bounded) :
    ∃ ψ : Form V, Prenex (s+4) ψ ∧ ∀ x : V → D, φ.sat x ↔ ψ.sat x := by
  have vv : Vars (plain D V) id := fun i => T.var ⟨i,rfl⟩
  have nn : Names (plain D V) id := fun _ k => k
  have e := φ.eval (r:=φ.rank) ⟨b,Nat.le_refl _⟩ vv
  exact prenex (globalLevel (nextIff.mp h) model e) nn

/-- This is genuine finite-basis compactness. No bound on the complexity
or kind of the sentences of the proposed basis is assumed. -/
theorem cutoff (h : FiniteBasisExists) :
    ∃ n, ∀ (M : Type) [Ar M], Fragment M (n+1) → BoundedInduction M := by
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

/-- A finite basis forces some adjacent entailment. -/
theorem finiteNext (h : FiniteBasisExists) : ∃ n, EntailsNext (n+1) := by
  obtain ⟨n,k⟩ := cutoff h
  exact ⟨n,fun D _ e => fragmentIff.mpr (boundedIff.mp (k D e) (n+2))⟩

/-- A finite basis gives one level for all arities and all bounded formulas in ℕ. -/
theorem wilkie (h : FiniteBasisExists) : DescriptiveCollapse := by
  obtain ⟨n,k⟩ := finiteNext h
  exact ⟨n+4,fun _ φ b => collapseAt k (standardModel _) φ b⟩

/-- Wilkie's implication, expressed via the equality Δ₀(ℕ) = E_d(ℕ).
The level d is independent of the arity and the formula. -/
theorem wilkieEquality (finite : FiniteBasisExists) :
    ∃ d : Nat, ∀ n : Nat, DeltaZero n = Level d n :=
  classesIff.mp (wilkie finite)

/-- In particular, failure of collapse already for unary languages
precludes a finite axiomatization by arbitrary first-order sentences. -/
theorem noncollapse (strict : ∀ d : Nat, DeltaZero 1 ≠ Level d 1) :
    ¬ FiniteBasisExists := by
  intro f
  obtain ⟨d,h⟩ := wilkieEquality f
  exact strict d (h 1)

/-- The same contrapositive phrased in terms of all bounded formulas. -/
theorem wilkieContrapositive (h : ¬ DescriptiveCollapse) : ¬ FiniteBasisExists :=
  fun f => h (wilkie f)

end FiniteBasis.BA.FO
