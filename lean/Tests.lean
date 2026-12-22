import FiniteBasis
/-! Read this file independently of the proof modules.
Lean checks the target types again with the main quantifiers exposed. -/
open FiniteBasis.BA FiniteBasis.BA.FO

-- There is no assumption of standardness in either of these model quantifiers.
example (r : Nat) (positive : 0 < r)
    (entails : ∀ (M : Type) [Ar M], PrenexInduction M r → PrenexInduction M (r+1)) :
    ∀ (M : Type) [Ar M], PrenexInduction M r ↔
      (∀ (V : Type) (φ : Form (Sum V Unit)), φ.bounded →
        ∀ v : V → M, Ind (fun x => φ.sat (Sum.elim v (fun _ => x)))) :=
  FO.adjacentCollapse r positive entails

-- In particular, the first level r = 1 is included.
example (h : ∀ (M : Type) [Ar M], PrenexInduction M 1 → PrenexInduction M 2) :
    ∀ (M : Type) [Ar M], PrenexInduction M 1 ↔ BoundedInduction M :=
  FO.adjacentCollapse 1 (by decide) h

-- The finite list is a list of arbitrary first-order sentences. There
-- is a single d before the quantifiers over arities, formulas and inputs.
example (Γ : List (Form Empty))
    (basis : ∀ (M : Type) [Ar M],
      (∀ φ ∈ Γ, φ.sat (fun e : Empty => (nomatch e : M))) ↔ BoundedInduction M) :
    ∃ d : Nat, ∀ n : Nat, ∀ φ : Form (Fin n), φ.bounded →
      ∃ ψ : Form (Fin n), Prenex d ψ ∧ ∀ x : Fin n → Nat, φ.sat x ↔ ψ.sat x :=
  wilkie ⟨Γ,basis⟩

example (f : FiniteBasisExists) :
    ∃ d : Nat, ∀ n : Nat, DeltaZero n = Level d n := wilkieEquality f

-- Smoke tests for the syntax, arithmetic, and separation of the two kinds
-- of quantification. The example predicate is "x is even".
private def evenForm : Form Unit :=
  let twice : Term (Sum Unit (Fin 1)) := .mul (.add .one .one) (.var (.inr 0))
  let x : Term (Sum Unit (Fin 1)) := .var (.inl ())
  .block (.var ()) (.neg (.or (.nle twice x) (.nle x twice)))

example : Prenex 1 evenForm := by
  apply Prenex.step
  exact .matrix ⟨⟨trivial,trivial⟩,Nat.le_refl 0⟩

example (x : Nat) : evenForm.sat (fun _ => x) ↔ ∃ n : Nat, 2*n = x := by
  simp only [evenForm, Form.sat, Term.val, Sum.elim_inl, Sum.elim_inr, Box]
  constructor
  · rintro ⟨v,_,k⟩
    exact ⟨v 0,by omega⟩
  · rintro ⟨n,rfl⟩
    refine ⟨fun _ => n,?_,?_⟩
    · intro i; change n ≤ 2*n; omega
    · change ¬ ((¬ (1+1)*n ≤ 2*n) ∨ ¬ (2*n ≤ (1+1)*n))
      omega

example : ¬ (Form.exists' (V:=Empty) (.le .zero .one)).bounded := fun h => h
example : ¬ models Nat [.nle .zero .one] :=
  fun h => h _ (.head _) (Nat.zero_le 1)
example : BoundedInduction Nat := natBounded
