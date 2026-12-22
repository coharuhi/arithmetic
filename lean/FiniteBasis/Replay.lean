import FiniteBasis.Prefix

/-!
Ground terms that query a counterfunction can make the same query twice.
The oracle must give equal answers in that case. Replace an arbitrary
transcript by a coherent one, reusing an earlier answer on repetitions.
A successful challenge is charged to the index supplying that answer.
-/

namespace FiniteBasis
universe u v
variable {A : Type u} {B : Type v} {m : Nat}

/-- A query tree written in evaluation order. -/
abbrev Queries (m : Nat) (A : Type u) (B : Type v) :=
  (i : Fin m) → (Fin i.val → B) → A

namespace Queries

variable (f : Queries m A B)

def ask (z : Fin m → B) (i : Fin m) : A := f i (fun j => z ⟨j.val, by omega⟩)

theorem ask_congr {z z' : Fin m → B} {i : Fin m}
    (h : ∀ j, j < i → z j = z' j) : f.ask z i = f.ask z' i := by
  apply congrArg (f i)
  funext j
  exact h ⟨j.val, by omega⟩ j.isLt

def ConsistentUpTo (z : Fin m → B) (s : Fin m → Fin m) (n : Nat) : Prop :=
  (∀ i, i.val < n → (s i ≤ i ∧ f.ask (z ∘ s) i = f.ask (z ∘ s) (s i))) ∧
  (∀ i j, i.val < n → j.val < n →
    f.ask (z ∘ s) i = f.ask (z ∘ s) j → s i = s j)

/-- Every ordinary sequence admits a consistent replay with no forward references. -/
theorem repair (z : Fin m → B) (n : Nat) (hn : n ≤ m) :
    ∃ s, f.ConsistentUpTo z s n := by
  classical
  induction n with
  | zero =>
    exact ⟨id, fun _ h => by omega, fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨s, hs, he⟩ := ih (by omega)
    let k : Fin m := ⟨n, by omega⟩
    have kn : k.val = n := rfl
    let a := f.ask (z ∘ s)
    have step : ∃ t, t ≤ k ∧ a k = a t ∧
          ∀ j, j.val < n → a k = a j → t = s j := by
      by_cases existsOld : ∃ j, j.val < n ∧ a k = a j
      · obtain ⟨j, hj, hjk⟩ := existsOld
        have hle := (hs j hj).1
        exact ⟨s j, by omega, hjk.trans (hs j hj).2,
          fun l hl hkl => he j l hj hl (hjk.symm.trans hkl)⟩
      · exact ⟨k, by omega, rfl, fun j hj hjk => (existsOld ⟨j, hj, hjk⟩).elim⟩
    obtain ⟨t, htk, hat, reuse⟩ := step
    let p : Fin m → Fin m := fun j => if j = k then t else s j
    have pk : p k = t := by simp [p]
    have old : ∀ j, j.val < n → p j = s j := by
      intro j hj
      exact ite_eq_right (by omega)
    have same : ∀ i, i.val ≤ n → f.ask (z ∘ p) i = a i := by
      intro i hi
      apply f.ask_congr
      intro j hj
      exact congrArg z (old j (by omega))
    refine ⟨p, ?_, ?_⟩
    · intro i hi
      by_cases h : i = k
      · subst i
        rw [pk, same k (by omega), same t (by omega)]
        exact ⟨htk, hat⟩
      · have hb := hs i (by omega)
        have hle := hb.1
        rw [old i (by omega), same i (by omega), same (s i) (by omega)]
        exact hb
    · intro i j hi hj hij
      rw [same i (by omega), same j (by omega)] at hij
      by_cases h : i = k
      · subst i
        by_cases h' : j = k
        · rw [h']
        · rw [pk, old j (by omega)]
          exact reuse j (by omega) hij
      · rw [old i (by omega)]
        by_cases h' : j = k
        · subst j
          rw [pk]
          exact (reuse i (by omega) hij.symm).symm
        · rw [old j (by omega)]
          exact he i j (by omega) (by omega) hij

/-- A winning disjunction against a single counterfunction, before replay. -/
def AgainstFunctions (good : A → B → Prop) : Prop :=
  ∀ (oracle : A → B) (z : Fin m → B),
    (∀ i, z i = oracle (f.ask z i)) → ∃ i, good (f.ask z i) (z i)

/-- The resulting menu at i is finite. It ranges over reindexings of previous
replies. Choosing one such reindexing per position requires no code in a model. -/
theorem replay {good : A → B → Prop} (h : f.AgainstFunctions good) (hm : 0 < m)
    (z : Fin m → B) :
    ∃ (i : Fin m) (p : Fin i.val → Fin i.val),
      good (f i (fun j => z ⟨(p j).val, by omega⟩)) (z i) := by
  classical
  obtain ⟨s, hs, he⟩ := f.repair z m (by omega)
  let a := f.ask (z ∘ s)
  let oracle := fun y : A =>
    if hy : ∃ j, a j = y then z (s (Classical.choose hy)) else z ⟨0, hm⟩
  have hc : ∀ i, (z ∘ s) i = oracle (f.ask (z ∘ s) i) := by
    intro i
    change z (s i) = oracle (a i)
    have hy : ∃ j, a j = a i := ⟨i, rfl⟩
    simp only [oracle, dite_eq_left hy]
    exact congrArg z (he _ _ i.isLt (Classical.choose hy).isLt (Classical.choose_spec hy).symm)
  obtain ⟨i, hi⟩ := h oracle (z ∘ s) hc
  rw [(hs i i.isLt).2] at hi
  let k := s i
  let p : Fin k.val → Fin k.val := fun j =>
    let l : Fin m := ⟨j.val, by omega⟩
    ⟨(s l).val, by
      have hle := (hs l l.isLt).1
      have hv : l.val = j.val := rfl
      omega⟩
  exact ⟨k, p, hi⟩

end Queries
end FiniteBasis
