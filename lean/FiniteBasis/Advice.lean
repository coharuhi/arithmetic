import Std

/-!
The finite argument behind equation (2) in "Adjacent collapse for bounded
induction and the linear-time hierarchy". The input and answer types can be
boxes inside a nonstandard model. No enumeration of either type is used.
-/

namespace FiniteBasis

universe u v
variable {X : Type u} {W : Type v} {m : Nat}

/-- A successful position must have a genuine answer. Its success may depend
on the entire question list and the replies strictly before the position.
This allows a menu of proposed answers at a position. -/
structure Offers (m : Nat) (R : X → W → Prop) where
  hit : Fin m → (Fin m → X) → (Fin m → W) → Prop
  sound : ∀ i x w, hit i x w → ∃ a, R (x i) a
  past : ∀ i x w w', (∀ j, j < i → w j = w' j) → (hit i x w ↔ hit i x w')

namespace Offers
variable {R : X → W → Prop} (g : Offers m R)

/-- Equation (1). The quantifier over legal answer vectors is universal. -/
def Wins : Prop :=
  ∀ x w, (∀ j, R (x j) (w j)) → ∃ j, g.hit j x w

/-- Only indices strictly greater than k are read from the advice s. -/
def Covered (k : Fin m) (s : Fin m → X) : Prop :=
  ∀ x w, (∀ j, k < j → x j = s j) →
    (∀ j, j ≤ k → R (x j) (w j)) → ∃ j, j ≤ k ∧ g.hit j x w

def Minimal (k : Fin m) (s : Fin m → X) : Prop :=
  g.Covered k s ∧ ∀ i, i < k → ∀ t, ¬ g.Covered i t

/-- RHS of (2). The existentially chosen vectors are padded to length m.
The current answer and later answers never affect the hit tests. -/
def Reject (k : Fin m) (s : Fin m → X) (q : X) : Prop :=
  ∃ x w, x k = q ∧ (∀ j, k < j → x j = s j) ∧
    (∀ j, j < k → R (x j) (w j)) ∧ ∀ j, j ≤ k → ¬ g.hit j x w

theorem hasMinimal [Nonempty X] (hm : 0 < m) (hw : g.Wins) :
    ∃ k s, g.Minimal k s := by
  classical
  have descend : ∀ n : Nat, ∀ k : Fin m, k.val ≤ n →
      ∀ s, g.Covered k s → ∃ i t, g.Minimal i t := by
    intro n
    induction n with
    | zero =>
      intro k hk s hs
      exact ⟨k, s, hs, fun i h => by omega⟩
    | succ n ih =>
      intro k hk s hs
      by_cases h : ∃ i, i < k ∧ ∃ t, g.Covered i t
      · obtain ⟨i, hi, t, ht⟩ := h
        exact ih i (by omega) t ht
      · exact ⟨k, s, hs, fun i hi t ht => h ⟨i, hi, t, ht⟩⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  have hl : ∀ j : Fin m, j ≤ last := by
    intro j
    simp only [last, Fin.le_def]
    omega
  apply descend m last (by omega) (fun _ => Classical.choice (inferInstance : Nonempty X))
  intro x w _ hlegal
  obtain ⟨j, hj⟩ := hw x w fun i => hlegal i (hl i)
  exact ⟨j, hl j, hj⟩

/-- A false rejection would remain a rejection after appending a real
answer to the prefix. This is the one step that needs strict causality. -/
theorem reject_sound {k : Fin m} {s : Fin m → X} {q : X}
    (hc : g.Covered k s) (hr : g.Reject k s q) : ¬ ∃ a, R q a := by
  obtain ⟨x, w, hq, ht, hprefix, hmiss⟩ := hr
  rintro ⟨a, ha⟩
  let u := fun j : Fin m => if j = k then a else w j
  have before : ∀ j, j < k → u j = w j := by
    intro j hj
    exact ite_eq_right (by omega)
  have legal : ∀ j, j ≤ k → R (x j) (u j) := by
    intro j hj
    by_cases h : j = k
    · subst j
      simpa only [u, ite_true, hq] using ha
    · have hlt : j < k := by omega
      rw [before j hlt]
      exact hprefix j hlt
  obtain ⟨i, hi, hit⟩ := hc x u ht legal
  exact hmiss i hi ((g.past i x u w (fun j hj => before j (by omega))).mp hit)

/-- The suffix extension need not consist of yes instances. -/
theorem reject_complete [Nonempty W] {k : Fin m} {s : Fin m → X} {q : X}
    (hmin : ∀ i, i < k → ∀ t, ¬ g.Covered i t)
    (hno : ¬ ∃ a, R q a) : g.Reject k s q := by
  classical
  let t := fun j : Fin m => if j = k then q else s j
  have prior : ∃ x w, (∀ j, k ≤ j → x j = t j) ∧
      (∀ j, j < k → R (x j) (w j)) ∧ ∀ j, j < k → ¬ g.hit j x w := by
    by_cases hz : k.val = 0
    · exact ⟨t, fun _ => Classical.choice (inferInstance : Nonempty W), fun _ _ => rfl,
          fun j hj => by omega, fun j hj => by omega⟩
    · let i : Fin m := ⟨k.val - 1, by omega⟩
      have hi : i.val = k.val - 1 := rfl
      apply Classical.byContradiction
      intro h
      apply hmin i (by omega) t
      intro x w htail hlegal
      apply Classical.byContradiction
      intro hfail
      exact h ⟨x, w, fun j hj => htail j (by omega),
        fun j hj => hlegal j (by omega),
        fun j hj hit => hfail ⟨j, by omega, hit⟩⟩
  obtain ⟨x, w, ht, hlegal, hmiss⟩ := prior
  have hq : x k = q := by simpa [t] using ht k (by omega)
  refine ⟨x, w, hq, ?_, hlegal, ?_⟩
  · intro j hj
    rw [ht j (by omega)]
    exact ite_eq_right (by omega)
  · intro j hj hit
    by_cases h : j = k
    · subst j
      exact hno (hq ▸ g.sound k x w hit)
    · exact hmiss j (by omega) hit

theorem certificate [Nonempty W] {k : Fin m} {s : Fin m → X}
    (h : g.Minimal k s) (q : X) :
    (¬ ∃ a, R q a) ↔ g.Reject k s q :=
  ⟨g.reject_complete h.2, g.reject_sound h.1⟩

/-- One fixed pair (k,s) works simultaneously for the whole input box. -/
theorem uniformComplement [Nonempty X] [Nonempty W]
    (hm : 0 < m) (hw : g.Wins) :
    ∃ k s, g.Minimal k s ∧ ∀ q, ((¬ ∃ a, R q a) ↔ g.Reject k s q) := by
  obtain ⟨k, s, h⟩ := g.hasMinimal hm hw
  exact ⟨k, s, h, g.certificate h⟩

end Offers
end FiniteBasis
