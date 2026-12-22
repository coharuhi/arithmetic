import FiniteBasis.Collapse
/-! An explicit first-order syntax. Variables live in V. An existential
block extends V by a finite set W. Single unbounded existential quantifiers
are available to axioms of a proposed finite basis. -/
namespace FiniteBasis.BA.FO
open Ar
variable {D : Type} [Ar D] {X V W : Type} {C : Ctx D X} {r s : Nat}

inductive Term (V : Type)
  | var (v : V)
  | zero
  | one
  | add (a b : Term V)
  | mul (a b : Term V)
inductive Form : Type → Type 1
  | le {V : Type} (a b : Term V) : Form V
  | nle {V : Type} (a b : Term V) : Form V
  | and {V : Type} (a b : Form V) : Form V
  | or {V : Type} (a b : Form V) : Form V
  | neg {V : Type} (a : Form V) : Form V
  | block {V W : Type} [Few W] (t : Term V) (a : Form (Sum V W)) : Form V
  | exists' {V : Type} (a : Form (Sum V Unit)) : Form V

def Term.val (t : Term V) (x : V → D) : D :=
  match t with
  | .var v => x v
  | .zero => 0
  | .one => 1
  | .add a b => a.val x + b.val x
  | .mul a b => a.val x * b.val x

def Form.sat {V : Type} (φ : Form V) (x : V → D) : Prop :=
  match φ with
  | .le a b => a.val x ≤ b.val x
  | .nle a b => ¬ a.val x ≤ b.val x
  | .and a b => a.sat x ∧ b.sat x
  | .or a b => a.sat x ∨ b.sat x
  | .neg a => ¬ a.sat x
  | @Form.block _ _ _ t a => ∃ w, Box (t.val x) w ∧ a.sat (Sum.elim x w)
  | .exists' a => ∃ y, a.sat (Sum.elim x (fun _ => y))

def Form.bounded {V : Type} (φ : Form V) : Prop :=
  match φ with
  | .le .. | .nle .. => True
  | .and a b | .or a b => a.bounded ∧ b.bounded
  | .neg a => a.bounded
  | @Form.block _ _ _ _ a => a.bounded
  | .exists' _ => False

/-- Sufficient alternating block count, starting with an existential.
Consecutive existential blocks merge. Negation switches the polarity. -/
def Form.rank {V : Type} (φ : Form V) : Nat :=
  match φ with
  | .le .. | .nle .. => 0
  | .and a b | .or a b => max a.rank b.rank
  | .neg a => a.rank + 1
  | @Form.block _ _ _ _ a => max 1 a.rank
  | .exists' _ => 0

def Form.grade (φ : Form V) (r : Nat) := φ.bounded ∧ φ.rank ≤ r
def Names (C : Ctx D X) (ρ : X → V → D) := ∀ t, C t → ∃ v, t = fun x => ρ x v
def Vars (C : Ctx D X) (ρ : X → V → D) := ∀ v, T C (fun x => ρ x v)
def push (ρ : X → V → D) (z : Ext X W D) := Sum.elim (ρ z.1) z.2
variable {ρ : X → V → D}
omit [Ar D] in
theorem Names.more (h : Names C ρ) (W : Type) :
    Names (bind C W) (push ρ) := by
  rintro _ (⟨t,a,rfl⟩|⟨i,rfl⟩)
  · obtain ⟨v,rfl⟩ := h _ a
    exact ⟨.inl v,rfl⟩
  · exact ⟨.inr i,rfl⟩
theorem Vars.more (h : Vars C ρ) (W : Type) :
    Vars (bind C W) (push ρ) := by
  rintro (v|w)
  · exact (h v).wk
  · exact slot w

theorem Term.eval (t : Term V) (h : Vars C ρ) : T C (fun x => t.val (ρ x)) := by
  induction t with
  | var v => exact h v
  | zero => exact .zero
  | one => exact .one
  | add _ _ p q => exact p.add q
  | mul _ _ p q => exact p.mul q
theorem Form.eval (φ : Form V) (g : φ.grade r) (h : Vars C ρ) :
    E C r (fun x => φ.sat (ρ x)) := by
  induction φ generalizing X r with
  | le a b => exact E.le (a.eval h) (b.eval h)
  | nle a b => exact E.nle (a.eval h) (b.eval h)
  | and a b p q =>
    simp only [grade,bounded,rank,Nat.max_le] at g
    exact (p ⟨g.1.1,g.2.1⟩ h).and (q ⟨g.1.2,g.2.2⟩ h)
  | or a b p q =>
    simp only [grade,bounded,rank,Nat.max_le] at g
    exact (p ⟨g.1.1,g.2.1⟩ h).or (q ⟨g.1.2,g.2.2⟩ h)
  | neg a p =>
    exact (p (r:=a.rank) ⟨g.1,Nat.le_refl _⟩ h).neg.lift g.2
  | block t a p =>
    simp only [grade,bounded,rank,Nat.max_le] at g
    cases r with
    | zero => omega
    | succ r => exact E.ex (t.eval h) (p ⟨g.1,g.2.2⟩ (h.more _))
  | exists' => exact False.elim g.1

theorem termReify {f : X → D} (h : T C f) (n : Names C ρ) :
    ∃ t : Term V, ∀ x, f x = t.val (ρ x) := by
  induction h with
  | var e => obtain ⟨v,rfl⟩ := n _ e; exact ⟨.var v,fun _ => rfl⟩
  | zero => exact ⟨.zero,fun _ => rfl⟩
  | one => exact ⟨.one,fun _ => rfl⟩
  | add _ _ h k =>
    obtain ⟨t,a⟩ := h
    obtain ⟨u,b⟩ := k
    exact ⟨.add t u,fun x => congrArg₂ (· + ·) (a x) (b x)⟩
  | mul _ _ h k =>
    obtain ⟨t,a⟩ := h
    obtain ⟨u,b⟩ := k
    exact ⟨.mul t u,fun x => congrArg₂ (· * ·) (a x) (b x)⟩

theorem reify {P : X → Prop} (h : E C r P) (n : Names C ρ) :
    ∃ φ : Form V, φ.grade r ∧ ∀ x, P x ↔ φ.sat (ρ x) := by
  induction h generalizing V with
  | le a b =>
    obtain ⟨t,f⟩ := termReify a n
    obtain ⟨u,g⟩ := termReify b n
    exact ⟨.le t u,⟨trivial,Nat.zero_le _⟩,fun x => Iff.of_eq
      (congrArg₂ (· ≤ ·) (f x) (g x))⟩
  | nle a b =>
    obtain ⟨t,f⟩ := termReify a n
    obtain ⟨u,g⟩ := termReify b n
    exact ⟨.nle t u,⟨trivial,Nat.zero_le _⟩,fun x => not_congr (Iff.of_eq
      (congrArg₂ (· ≤ ·) (f x) (g x)))⟩
  | and _ _ p q =>
    obtain ⟨a,u,e⟩ := p n
    obtain ⟨b,v,f⟩ := q n
    exact ⟨.and a b,⟨⟨u.1,v.1⟩,Nat.max_le.mpr ⟨u.2,v.2⟩⟩,fun x => and_congr (e x) (f x)⟩
  | or _ _ p q =>
    obtain ⟨a,u,e⟩ := p n
    obtain ⟨b,v,f⟩ := q n
    exact ⟨.or a b,⟨⟨u.1,v.1⟩,Nat.max_le.mpr ⟨u.2,v.2⟩⟩,fun x => or_congr (e x) (f x)⟩
  | neg _ p =>
    obtain ⟨a,u,e⟩ := p n
    exact ⟨.neg a,⟨u.1,Nat.succ_le_succ u.2⟩,fun x => not_congr (e x)⟩
  | ex t _ p =>
    obtain ⟨a,u,e⟩ := p (n.more _)
    obtain ⟨b,f⟩ := termReify t n
    exact ⟨.block b a,⟨u.1,Nat.max_le.mpr ⟨Nat.succ_pos _,u.2⟩⟩,
      fun x => exists_congr fun w => and_congr (by rw [f x]) (e (x,w))⟩

def sectionAt (φ : Form (Sum V Unit)) (v : V → D) :=
  fun x => φ.sat (Sum.elim v (fun _ => x))
def Fragment (D : Type) [Ar D] (r : Nat) :=
  ∀ (V : Type) (φ : Form (Sum V Unit)), φ.grade r → ∀ v : V → D, Ind (sectionAt φ v)
def BoundedInduction (D : Type) [Ar D] :=
  ∀ (V : Type) (φ : Form (Sum V Unit)), φ.bounded → ∀ v : V → D, Ind (sectionAt φ v)

theorem lineVars (v : V → D) : Vars (line D) (fun x => Sum.elim v (fun _ : Unit => x)) := by
  rintro (a|_)
  · exact lit _
  · exact lineId
theorem fragmentIff : Fragment D r ↔ IE D r := by
  constructor
  · intro j P h
    have n : Names (line D) (fun x => Sum.elim id (fun _ : Unit => x)) := by
      rintro _ (rfl|⟨c,rfl⟩)
      · exact ⟨.inr (),rfl⟩
      · exact ⟨.inl c,rfl⟩
    obtain ⟨φ,hφ,k⟩ := reify h n
    have e : P = sectionAt φ id := funext fun x => propext (k x)
    exact e.symm ▸ j D φ hφ id
  · intro j V φ hφ v
    exact j _ (φ.eval hφ (lineVars v))

theorem boundedIff : BoundedInduction D ↔ Delta D := by
  constructor
  · intro h n
    exact fragmentIff.mp (fun V φ hφ => h V φ hφ.1)
  · intro h V φ hφ
    exact fragmentIff.mpr (h φ.rank) V φ ⟨hφ,Nat.le_refl _⟩

def EntailsNext (r : Nat) := ∀ (D : Type) [Ar D], Fragment D r → Fragment D (r+1)
theorem nextIff : EntailsNext r ↔ Adjacent r :=
  ⟨fun h M _ a => fragmentIff.mp (h M (fragmentIff.mpr a)),
   fun h M _ a => fragmentIff.mpr (h M (fragmentIff.mp a))⟩

theorem adjacent (h : EntailsNext (s+1)) :
    ∀ (M : Type) [Ar M], Fragment M (s+1) ↔ BoundedInduction M :=
  fun M _ => fragmentIff.trans (((adjacentIff s).mp (nextIff.mp h) M).trans boundedIff.symm)
end FiniteBasis.BA.FO
