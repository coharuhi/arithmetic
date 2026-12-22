import FiniteBasis.Small
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}

def Same (C : Ctx D X) (x y : X) := ∀ f, C f → f x = f y
omit [Ar D] in
theorem Same.more {x y : X} (h : Same C x y) (v : V → D) :
    Same (bind C V) (x,v) (y,v) := by
  rintro _ (⟨t,k,rfl⟩|⟨i,rfl⟩)
  · exact h t k
  · rfl
theorem T.same {x y : X} (h : T C f) (k : Same C x y) : f x = f y := by
  induction h with
  | var a => exact k _ a
  | zero | one => rfl
  | add _ _ p q => exact congrArg₂ (· + ·) p q
  | mul _ _ p q => exact congrArg₂ (· * ·) p q
theorem E.same {x y : X} (h : E C r P) (k : Same C x y) : P x ↔ P y := by
  induction h with
  | le a b => exact Iff.of_eq (congrArg₂ (· ≤ ·) (a.same k) (b.same k))
  | nle a b => exact not_congr (Iff.of_eq (congrArg₂ (· ≤ ·) (a.same k) (b.same k)))
  | and _ _ p q => exact and_congr (p k) (q k)
  | or _ _ p q => exact or_congr (p k) (q k)
  | neg _ p => exact not_congr (p k)
  | ex t _ p =>
    exact exists_congr fun w => and_congr (by rw [t.same k]) (p (k.more w))
theorem Small.same {x y : X} (h : Small C r f) (k : Same C x y) : f x = f y :=
  (h.2.same (k.more (fun _ => f x))).mp rfl

def Exhaust (C : Ctx D X) (F : Nat → Ctx D X) :=
  ∀ t, C t → ∃ j, ∀ k, j ≤ k → F k t
omit [Ar D] in
theorem Exhaust.more {F : Nat → Ctx D X} (h : Exhaust C F) (V : Type) :
    Exhaust (bind C V) (fun k => bind (F k) V) := by
  rintro _ (⟨t,k,rfl⟩|⟨i,rfl⟩)
  · obtain ⟨j,hj⟩ := h _ k
    exact ⟨j,fun l hl => .inl ⟨_,hj l hl,rfl⟩⟩
  · exact ⟨0,fun _ _ => .inr ⟨i,rfl⟩⟩
theorem eventPair {P Q : Nat → Prop} (p : ∃ j, ∀ k, j ≤ k → P k)
    (q : ∃ j, ∀ k, j ≤ k → Q k) : ∃ j, ∀ k, j ≤ k → P k ∧ Q k := by
  obtain ⟨j,h⟩ := p
  obtain ⟨l,g⟩ := q
  exact ⟨j+l,fun k e => ⟨h k (by omega),g k (by omega)⟩⟩
theorem eventAll [Few V] {P : V → Nat → Prop} (h : ∀ i, ∃ j, ∀ k, j ≤ k → P i k) :
    ∃ j, ∀ k, j ≤ k → ∀ i, P i k := by
  obtain ⟨l,hl⟩ := Few.cover (V:=V)
  suffices a : ∃ j, ∀ k, j ≤ k → ∀ i ∈ l, P i k by
    obtain ⟨j,g⟩ := a
    exact ⟨j,fun k p i => g k p i (hl i)⟩
  clear hl
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨j,m⟩ := eventPair (h i) ih
    exact ⟨j,fun k e => List.forall_mem_cons.mpr (m k e)⟩
variable {F : Nat → Ctx D X}
theorem T.support (h : T C f) (a : Exhaust C F) : ∃ j, ∀ k, j ≤ k → T (F k) f := by
  induction h with
  | var h => obtain ⟨j,b⟩ := a _ h; exact ⟨j,fun _ m => .var (b _ m)⟩
  | zero => exact ⟨0,fun _ _ => .zero⟩
  | one => exact ⟨0,fun _ _ => .one⟩
  | add _ _ p q =>
    obtain ⟨j,b⟩ := eventPair p q
    exact ⟨j,fun _ m => (b _ m).1.add (b _ m).2⟩
  | mul _ _ p q =>
    obtain ⟨j,b⟩ := eventPair p q
    exact ⟨j,fun _ m => (b _ m).1.mul (b _ m).2⟩
theorem E.support (h : E C r P) (a : Exhaust C F) : ∃ j, ∀ k, j ≤ k → E (F k) r P := by
  induction h with
  | le t u =>
    obtain ⟨j,b⟩ := eventPair (t.support a) (u.support a)
    exact ⟨j,fun _ m => .le (b _ m).1 (b _ m).2⟩
  | nle t u =>
    obtain ⟨j,b⟩ := eventPair (t.support a) (u.support a)
    exact ⟨j,fun _ m => .nle (b _ m).1 (b _ m).2⟩
  | and _ _ p q =>
    obtain ⟨j,b⟩ := eventPair (p a) (q a)
    exact ⟨j,fun _ m => (b _ m).1.and (b _ m).2⟩
  | or _ _ p q =>
    obtain ⟨j,b⟩ := eventPair (p a) (q a)
    exact ⟨j,fun _ m => (b _ m).1.or (b _ m).2⟩
  | neg _ p =>
    obtain ⟨j,b⟩ := p a
    exact ⟨j,fun _ m => (b _ m).neg⟩
  | ex t _ q =>
    obtain ⟨j,b⟩ := eventPair (t.support a) (q (a.more _))
    exact ⟨j,fun _ m => .ex (b _ m).1 (b _ m).2⟩
theorem Small.support (h : Small C r f) (a : Exhaust C F) :
    ∃ j, ∀ k, j ≤ k → Small (F k) r f := by
  obtain ⟨⟨_,t,h⟩,e⟩ := h
  obtain ⟨j,b⟩ := eventPair (t.support a) (e.support (a.more _))
  exact ⟨j,fun _ m => ⟨⟨_,(b _ m).1,h⟩,(b _ m).2⟩⟩
end FiniteBasis.BA
