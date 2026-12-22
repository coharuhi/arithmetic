import FiniteBasis.Product
/-! Transfer for the restricted ultrapower. Both directions are proved
by induction on the derivation of the existential block bound. -/
namespace FiniteBasis.BA.System
open Ar Lean.Grind
noncomputable section
variable {D I X Y V W : Type} [Ar D] {s r : Nat} {L : System D I s}
 {A : Ctx L.K X} {B : Ctx D Y} {R : X → (I → Y) → Prop}

def Related (L : System D I s) (R : X → (I → Y) → Prop) (f : X → L.K) (g : Y → D) :=
  ∀ x y, R x y → Ev (f x) (fun i => g (y i))
def Truth (L : System D I s) (R : X → (I → Y) → Prop) (P : X → Prop) (Q : Y → Prop) :=
  ∀ x y, R x y → (P x ↔ L.u.big (fun i => Q (y i)))
structure Link (L : System D I s) (A : Ctx L.K X) (B : Ctx D Y) (R : X → (I → Y) → Prop) : Prop where
  pull : ∀ x y, R x y → MapS B L.ctx (s+1) y
  out : ∀ f, A f → ∃ g, B g ∧ Related L R f g
  back : ∀ g, B g → ∃ f, A f ∧ Related L R f g

def extR (L : System D I s) (R : X → (I → Y) → Prop) (V : Type)
    (x : Ext X V L.K) (y : I → Ext Y V D) :=
  R x.1 (fun i => (y i).1) ∧ ∀ j,
    L.Good (fun i => (y i).2 j) ∧ Ev (x.2 j) (fun i => (y i).2 j)
theorem Link.bindPair (a : Link L A B R) (V : Type) :
    Link L (bind A V) (bind B V) (extR L R V) where
  pull x y e := (a.pull _ _ e.1).pair (v:=fun i => (y i).2) fun j => (e.2 j).1
  out := by
    rintro _ (⟨t,h,rfl⟩|⟨j,rfl⟩)
    · obtain ⟨g,b,k⟩ := a.out t h
      exact ⟨_,.inl ⟨g,b,rfl⟩,fun _ _ e => k _ _ e.1⟩
    · exact ⟨_,.inr ⟨j,rfl⟩,fun _ _ e => (e.2 j).2⟩
  back := by
    rintro _ (⟨t,h,rfl⟩|⟨j,rfl⟩)
    · obtain ⟨g,b,k⟩ := a.back t h
      exact ⟨_,.inl ⟨g,b,rfl⟩,fun _ _ e => k _ _ e.1⟩
    · exact ⟨_,.inr ⟨j,rfl⟩,fun _ _ e => (e.2 j).2⟩

theorem Link.termOut (a : Link L A B R) {f} (h : T A f) :
    ∃ g, T B g ∧ Related L R f g := by
  induction h with
  | var h => obtain ⟨g,d,k⟩ := a.out _ h; exact ⟨_,.var d,k⟩
  | zero => exact ⟨_,.zero,fun _ _ _ => ev0⟩
  | one => exact ⟨_,.one,fun _ _ _ => ev1⟩
  | add _ _ p q =>
    obtain ⟨_,b,d⟩ := p
    obtain ⟨_,c,e⟩ := q
    exact ⟨_,b.add c,fun x y k => (d x y k).add (e x y k)⟩
  | mul _ _ p q =>
    obtain ⟨_,b,d⟩ := p
    obtain ⟨_,c,e⟩ := q
    exact ⟨_,b.mul c,fun x y k => (d x y k).mul (e x y k)⟩

theorem Link.termBack (a : Link L A B R) {g} (h : T B g) :
    ∃ f, T A f ∧ Related L R f g := by
  induction h with
  | var h => obtain ⟨g,d,k⟩ := a.back _ h; exact ⟨_,.var d,k⟩
  | zero => exact ⟨_,.zero,fun _ _ _ => ev0⟩
  | one => exact ⟨_,.one,fun _ _ _ => ev1⟩
  | add _ _ p q =>
    obtain ⟨_,b,d⟩ := p
    obtain ⟨_,c,e⟩ := q
    exact ⟨_,b.add c,fun x y k => (d x y k).add (e x y k)⟩
  | mul _ _ p q =>
    obtain ⟨_,b,d⟩ := p
    obtain ⟨_,c,e⟩ := q
    exact ⟨_,b.mul c,fun x y k => (d x y k).mul (e x y k)⟩

theorem Truth.and {P P' Q Q'} (a : Truth L R P Q) (b : Truth L R P' Q') :
    Truth L R (fun x => P x ∧ P' x) (fun y => Q y ∧ Q' y) :=
  fun x y h => (and_congr (a x y h) (b x y h)).trans L.u.both.symm
theorem Truth.or {P P' Q Q'} (a : Truth L R P Q) (b : Truth L R P' Q') :
    Truth L R (fun x => P x ∨ P' x) (fun y => Q y ∨ Q' y) :=
  fun x y h => (or_congr (a x y h) (b x y h)).trans L.u.either.symm
theorem Truth.neg {P Q} (a : Truth L R P Q) :
    Truth L R (fun x => ¬ P x) (fun y => ¬ Q y) :=
  fun x y h => (not_congr (a x y h)).trans (L.u.flip _).symm
theorem Related.le {f g f' g'} (a : Related L R f g) (b : Related L R f' g') :
    Truth L R (fun x => f x ≤ f' x) (fun y => g y ≤ g' y) :=
  fun x y h => (a x y h).le (b x y h)

theorem Link.project (a : Link L A B R) [Few V] {f g}
    {P : Ext X V L.K → Prop} {Q : Ext Y V D → Prop}
    (b : Related L R f g) (c : Truth L (extR L R V) P Q)
    (t : T B g) (e : E (bind B V) (s+1) Q) :
    Truth L R (fun x => ∃ v, Box (f x) v ∧ P (x,v))
      (fun y => ∃ v, Box (g y) v ∧ Q (y,v)) := by
  intro x y h
  have be := b x y h
  constructor
  · rintro ⟨w,hw,k⟩
    let ys := fun i => (y i,fun j => rep (w j) i)
    have er : extR L R V (x,w) ys := ⟨h,fun j => ⟨repGood _,self _⟩⟩
    have d := (c _ _ er).mp k
    have l := L.u.all (f:=fun j i => rep (w j) i ≤ g (y i))
      fun j => ((self (w j)).le be).mp (hw j)
    exact L.u.mono (L.u.meet l d) fun i z => ⟨(ys i).2,z.1,z.2⟩
  · intro z
    obtain ⟨w,hw,k⟩ := L.ind.tuple t e
    have d := L.u.mono z fun i v => k (y i) v
    let sm := fun j => (hw j).map (a.pull _ _ h)
    let v := fun j => obj (L:=L) (sm j)
    have er : extR L R V (x,v) (fun i => (y i,w (y i))) :=
      ⟨h,fun j => ⟨sm j,ofMk (sm j)⟩⟩
    exact ⟨v,fun j => ((ofMk (L:=L) (sm j)).le be).mpr
      (L.u.mono d fun _ u => u.1 j), (c _ _ er).mpr (L.u.mono d fun _ u => u.2)⟩

theorem Link.outE (a : Link L A B R) {P} (e : E A r P) (k : r ≤ s+1) :
    ∃ Q, E B r Q ∧ Truth L R P Q := by
  induction e generalizing Y with
  | le h l =>
    obtain ⟨_,m,b⟩ := a.termOut h
    obtain ⟨_,n,c⟩ := a.termOut l
    exact ⟨_,.le m n,b.le c⟩
  | nle h l =>
    obtain ⟨_,m,b⟩ := a.termOut h
    obtain ⟨_,n,c⟩ := a.termOut l
    exact ⟨_,.nle m n,(b.le c).neg⟩
  | and _ _ p q =>
    obtain ⟨_,m,b⟩ := p a k
    obtain ⟨_,n,c⟩ := q a k
    exact ⟨_,m.and n,b.and c⟩
  | or _ _ p q =>
    obtain ⟨_,m,b⟩ := p a k
    obtain ⟨_,n,c⟩ := q a k
    exact ⟨_,m.or n,b.or c⟩
  | neg _ p =>
    obtain ⟨_,m,b⟩ := p a (by omega)
    exact ⟨_,m.neg,b.neg⟩
  | ex t _ p =>
    obtain ⟨_,m,b⟩ := a.termOut t
    obtain ⟨_,n,c⟩ := p (a.bindPair _) k
    exact ⟨_,E.ex m n,a.project b c m (n.lift k)⟩

theorem Link.backE (a : Link L A B R) {Q} (e : E B r Q) (k : r ≤ s+1) :
    ∃ P, E A r P ∧ Truth L R P Q := by
  induction e generalizing X with
  | le h l =>
    obtain ⟨_,m,b⟩ := a.termBack h
    obtain ⟨_,n,c⟩ := a.termBack l
    exact ⟨_,.le m n,b.le c⟩
  | nle h l =>
    obtain ⟨_,m,b⟩ := a.termBack h
    obtain ⟨_,n,c⟩ := a.termBack l
    exact ⟨_,.nle m n,(b.le c).neg⟩
  | and _ _ p q =>
    obtain ⟨_,m,b⟩ := p a k
    obtain ⟨_,n,c⟩ := q a k
    exact ⟨_,m.and n,b.and c⟩
  | or _ _ p q =>
    obtain ⟨_,m,b⟩ := p a k
    obtain ⟨_,n,c⟩ := q a k
    exact ⟨_,m.or n,b.or c⟩
  | neg _ p =>
    obtain ⟨_,m,b⟩ := p a (by omega)
    exact ⟨_,m.neg,b.neg⟩
  | ex t e p =>
    obtain ⟨_,m,b⟩ := a.termBack t
    obtain ⟨_,n,c⟩ := p (a.bindPair _) k
    exact ⟨_,E.ex m n,a.project b c t (e.lift k)⟩
end
end FiniteBasis.BA.System
