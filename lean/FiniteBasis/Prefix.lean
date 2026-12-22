import FiniteBasis.Advice

/-!
Turning a finite list of proposed maxima into a fixed suffix.
The existence of a suitable list of strategies is a hypothesis.
This file does not use a satisfaction predicate or a proof calculus.
-/

namespace FiniteBasis
universe u v
variable {X : Type u} {W : Type v} {m : Nat}

/-- A decoded table with arbitrary padding after its last valid position. -/
structure Table (m : Nat) (W : Type v) where
  len : Nat
  data : Fin m → W

def Table.Valid (R : X → W → Prop) (x : Fin m → X) (t : Table m W) : Prop :=
  t.len ≤ m ∧ ∀ j, j.val < t.len → R (x j) (t.data j)

/-- An attempt sees only strictly earlier replies, even at the type level. -/
abbrev Attempts (m : Nat) (X : Type u) (W : Type v) :=
  (i : Fin m) → (Fin m → X) → (Fin i.val → Table m W) → Table m W

namespace Attempts
variable (f : Attempts m X W) (R : X → W → Prop)

/-- What is needed from the finite disjunction for a maximal valid length. -/
def BeatsChallenges : Prop :=
  ∀ x (z : Fin m → Table m W), ∃ i,
    (z i).Valid R x →
      let t := f i x (fun j => z ⟨j.val, by omega⟩)
      t.Valid R x ∧ (z i).len ≤ t.len

/-- Replies expose the current answer to the *next* attempt.
Padding with a fixed value prevents information leaking through the tail. -/
def reply (pad : W) (w : Fin m → W) (j : Fin m) : Table m W :=
  ⟨j.val + 1, fun k => if k ≤ j then w k else pad⟩

def play (pad : W) (i : Fin m) (x : Fin m → X) (w : Fin m → W) : Table m W :=
  f i x (fun j => reply pad w ⟨j.val, by omega⟩)

theorem play_past (pad : W) (i : Fin m) (x : Fin m → X)
    (w w' : Fin m → W) (h : ∀ j, j < i → w j = w' j) :
    f.play pad i x w = f.play pad i x w' := by
  apply congrArg (f i x)
  funext j
  unfold reply
  apply congrArg (Table.mk _)
  funext k
  split
  · rename_i hk
    change k.val ≤ j.val at hk
    exact h k (by omega)
  · rfl

def offers (pad : W) : Offers m R where
  hit i x w := R (x i) ((f.play pad i x w).data i)
  sound i x w h := ⟨_, h⟩
  past i x w w' h := by rw [f.play_past pad i x w w' h]

theorem wins (pad : W) (h : f.BeatsChallenges R) : (f.offers R pad).Wins := by
  intro x w hall
  obtain ⟨i, good⟩ := h x (reply pad w)
  have legal : (reply pad w i).Valid R x := by
    refine ⟨by simp only [reply]; omega, ?_⟩
    intro j hj
    change j.val < i.val + 1 at hj
    simpa [reply, show j ≤ i by omega] using hall j
  have res : (f.play pad i x w).Valid R x ∧ i.val + 1 ≤ (f.play pad i x w).len :=
    good legal
  exact ⟨i, res.1.2 i (by omega)⟩

/-- Complete composition of the finite challenge and advice arguments. -/
theorem complementOfChallenges [Nonempty X] (pad : W) (hm : 0 < m)
    (h : f.BeatsChallenges R) :
    ∃ k s, (f.offers R pad).Minimal k s ∧
      ∀ q, ((¬ ∃ a, R q a) ↔ (f.offers R pad).Reject k s q) := by
  letI : Nonempty W := ⟨pad⟩
  exact (f.offers R pad).uniformComplement hm (f.wins R pad h)

end Attempts
end FiniteBasis
