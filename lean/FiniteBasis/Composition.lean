import FiniteBasis.Replay

/-!
Use raw codes at the input to the counterfunction. Even two different
encodings of the same table can be distinguished by the counterfunction.
The mathematical hypotheses below are explicit and are not postulated axioms.
-/
namespace FiniteBasis
universe u v w
variable {X : Type u} {W : Type v} {C : Type w} {m : Nat} {R : X → W → Prop}

/-- Only two implications about a coding of answer tables are used here.
Reading an invalid code is allowed to give an arbitrary answer. -/
structure Coding (m : Nat) (R : X → W → Prop) (C : Type w) where
  encode : Table m W → C
  read : C → Fin m → W
  valid : (Fin m → X) → C → Prop
  len : C → Nat
  write_ok : ∀ x t, t.Valid R x → valid x (encode t) ∧ len (encode t) = t.len
  read_ok : ∀ x c, valid x c → ∀ i, i.val < len c → R (x i) (read c i)

namespace Coding
variable (d : Coding m R C) (f : (Fin m → X) → Queries m C C) (pad : W)

def score (x : Fin m → X) (c z : C) : Prop :=
  d.valid x z → d.valid x c ∧ d.len z ≤ d.len c

/-- All functions between the two displayed finite index types are allowed.
No enumeration of X, W or C occurs. -/
def menu (pad : W) : Offers m R where
  hit i x w := ∃ p : Fin i.val → Fin i.val,
    R (x i) (d.read (f x i (fun j =>
      d.encode (Attempts.reply pad w ⟨(p j).val, by omega⟩))) i)
  sound := by
    rintro i x w ⟨p, hp⟩
    exact ⟨_, hp⟩
  past := by
    intro i x w w' he
    have same : ∀ j : Fin i.val,
        Attempts.reply pad w ⟨j.val, by omega⟩ =
        Attempts.reply pad w' ⟨j.val, by omega⟩ := by
      intro j
      unfold Attempts.reply
      apply congrArg (Table.mk _)
      funext k
      split
      · rename_i h
        change k.val ≤ j.val at h
        exact he k (by omega)
      · rfl
    simp only [same]

theorem menuWins (hm : 0 < m)
    (h : ∀ x, (f x).AgainstFunctions (d.score x)) :
    (d.menu f pad).Wins := by
  intro x w hall
  let z := fun j => d.encode (Attempts.reply pad w j)
  obtain ⟨i, p, hi⟩ := (f x).replay (h x) hm z
  have hw : (Attempts.reply pad w i).Valid R x := by
    refine ⟨i.isLt, ?_⟩
    intro j hj
    change j.val < i.val + 1 at hj
    simpa [Attempts.reply, show j ≤ i by omega] using hall j
  obtain ⟨hv, hlen⟩ := d.write_ok x _ hw
  obtain ⟨hc, hge⟩ := hi hv
  change d.len (z i) = i.val + 1 at hlen
  exact ⟨i, p, d.read_ok x _ hc i (by omega)⟩

/-- From a disjunction for a single counterfunction to uniform advice on
the entire box. The suffix is chosen before the tested question. -/
theorem uniformOfOracle [Nonempty X] (hm : 0 < m)
    (h : ∀ x, (f x).AgainstFunctions (d.score x)) :
    ∃ k s, (d.menu f pad).Minimal k s ∧
      ∀ q, ((¬ ∃ a, R q a) ↔ (d.menu f pad).Reject k s q) := by
  letI : Nonempty W := ⟨pad⟩
  exact (d.menu f pad).uniformComplement hm (d.menuWins f pad hm h)

end Coding
end FiniteBasis
