import Std

/-!
The obstruction in Section 3 of the adjacent collapse manuscript.
The public generators, answer generators and finitary operations can come
from any expansion. The lengths and the coordinates of a table live in D.
-/

namespace FiniteBasis
universe u

/-- An operation family on the ambient domain, with arbitrary finite arities. -/
structure Generators (D : Type u) where
  base : D → Prop
  answer : Nat → D → Prop
  op : (n : Nat) → ((Fin n → D) → D) → Prop

namespace Generators
variable {D : Type u} (g : Generators D)

inductive Hull (allowed : Nat → Prop) : D → Prop
  | param (x) : g.base x → Hull allowed x
  | reply (i x) : allowed i → g.answer i x → Hull allowed x
  | app {n} (f : (Fin n → D) → D) (v : Fin n → D) :
      g.op n f → (∀ j, Hull allowed (v j)) → Hull allowed (f v)

abbrev Full (x : D) := g.Hull (fun _ => True) x
abbrev Before (j : Nat) (x : D) := g.Hull (fun i => i < j) x

private theorem finiteBound {n : Nat} {P : Fin n → Nat → Prop}
    (h : ∀ i, ∃ b, ∀ j, b ≤ j → P i j) :
    ∃ b, ∀ j, b ≤ j → ∀ i, P i j := by
  induction n with
  | zero => exact ⟨0, fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := ih (P := fun i j => P i.succ j) (fun i => h i.succ)
    refine ⟨max a b, ?_⟩
    intro j hj i
    exact Fin.cases (ha j (by omega)) (hb j (by omega)) i

/-- Every element uses only finitely many of the answer generators. -/
theorem finiteSupport {x : D} (h : g.Full x) :
    ∃ b, ∀ j, b ≤ j → g.Before j x := by
  induction h with
  | param x hx => exact ⟨0, fun _ _ => .param x hx⟩
  | reply i x _ hx => exact ⟨i+1, fun _ hj => .reply i x hj hx⟩
  | app f v hf _ ih =>
    obtain ⟨b, hb⟩ := finiteBound (P := fun i j => g.Before j (v i)) ih
    exact ⟨b, fun j hj => .app f v hf (hb j hj)⟩

theorem tupleSupport {d : Nat} {v : Fin d → D} (h : ∀ i, g.Full (v i)) :
    ∃ j, ∀ i, g.Before j (v i) := by
  obtain ⟨b, hb⟩ := finiteBound (P := fun i j => g.Before j (v i))
    (fun i => g.finiteSupport (h i))
  exact ⟨b, hb b (Nat.le_refl b)⟩

end Generators

/-- The arithmetic and model-theoretic inputs to the cut argument.
The first field says that an ordinary number has only ordinary predecessors.
The second and third concern prefix coding and validity of decoded rows.
The last expresses defeat of terms which use only earlier answers. -/
structure Rows {D : Type u} [LT D] (g : Generators D) (d : Nat)
    (num : Nat → D) (valid : D → (Fin d → D) → Prop)
    (correct : Nat → (Fin d → D) → Prop) : Prop where
  initial : ∀ t j, ¬ num j < t → ∃ k, t = num k
  encode : ∀ n, ∃ v, (∀ i, g.Full (v i)) ∧ valid (num n) v
  decode : ∀ t v j, valid t v → num j < t → correct j v
  defeat : ∀ j v, (∀ i, g.Before j (v i)) → ¬ correct j v

def feasible {D : Type u} {d : Nat} (g : Generators D)
    (valid : D → (Fin d → D) → Prop) (t : D) : Prop :=
  ∃ v, (∀ i, g.Full (v i)) ∧ valid t v

namespace Rows
variable {D : Type u} [LT D] {g : Generators D} {d : Nat} {num : Nat → D}
  {valid : D → (Fin d → D) → Prop} {correct : Nat → (Fin d → D) → Prop}

theorem standardCut (h : Rows g d num valid correct) (t : D) :
    feasible g valid t ↔ ∃ k, t = num k := by
  constructor
  · rintro ⟨v, hg, hv⟩
    obtain ⟨j, hj⟩ := g.tupleSupport hg
    exact h.initial t j fun hlt => h.defeat j v hj (h.decode t v j hv hlt)
  · rintro ⟨k, rfl⟩
    exact h.encode k

/-- Induction already fails on the hull for this single predicate. -/
theorem inductionFails (h : Rows g d num valid correct) (succ : D → D)
    (hs : ∀ n, succ (num n) = num (n+1)) (a : D) (ha : g.Full a)
    (big : ∀ n, num n < a) :
    ¬ (feasible g valid (num 0) →
      (∀ x, g.Full x → feasible g valid x → feasible g valid (succ x)) →
      ∀ x, g.Full x → feasible g valid x) := by
  intro ind
  have step : ∀ x, g.Full x → feasible g valid x → feasible g valid (succ x) := by
    intro x _ hx
    obtain ⟨n, rfl⟩ := (h.standardCut x).mp hx
    exact (h.standardCut _).mpr ⟨n+1, hs n⟩
  obtain ⟨v, hv, hvalid⟩ := ind (h.encode 0) step a ha
  obtain ⟨j, hj⟩ := g.tupleSupport hv
  exact h.defeat j v hj (h.decode a v j hvalid (big j))

end Rows
end FiniteBasis
