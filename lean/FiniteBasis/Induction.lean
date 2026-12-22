import FiniteBasis.Transfer
namespace FiniteBasis.BA.System
open Ar Lean.Grind
noncomputable section
variable {D I X Y V W : Type} [Ar D] {s r : Nat} {L : System D I s}
 {A : Ctx L.K X} {B : Ctx D Y} {R : X → (I → Y) → Prop}

def point (L : System D I s) (x : L.K) (y : I → Ext I Unit D) :=
    (∀ i, (y i).1 = i) ∧ L.Good (fun i => (y i).2 ()) ∧ Ev x (fun i => (y i).2 ())

theorem pointLink (L : System D I s) :
    Link L (line L.K) (bind L.Good Unit) L.point where
  pull x y e := by
    rintro _ (⟨t,h,rfl⟩|⟨i,rfl⟩)
    · change Small L.ctx (s+1) (fun i => t (y i).1)
      simp only [e.1]; exact h
    · exact e.2.1
  out := by
    rintro _ (rfl|⟨c,rfl⟩)
    · exact ⟨_,.inr ⟨(),rfl⟩,fun _ _ h => h.2.2⟩
    · refine ⟨_,.inl ⟨_,repGood c,rfl⟩,?_⟩
      intro _ y h
      change Ev c (fun i => rep c (y i).1)
      simp only [h.1]; exact self _
  back := by
    rintro _ (⟨t,h,rfl⟩|⟨i,rfl⟩)
    · refine ⟨_,.inr ⟨obj h,rfl⟩,?_⟩
      intro _ y k
      change Ev (obj h) (fun i => t (y i).1)
      simp only [k.1]; exact ofMk h
    · exact ⟨_,.inl rfl,fun _ _ h => h.2.2⟩

theorem induction (L : System D I s) : IE L.K (s+1) := by
  intro P e h0 step a
  obtain ⟨Q,hq,k⟩ := (pointLink L).outE e (Nat.le_refl _)
  let F := fun i y => Q (i,fun _ => y)
  have link (x : L.K) (t : I → D) (ht : L.Good t) (v : Ev x t) :
      P x ↔ L.u.big (fun i => F i (t i)) :=
    k x (fun i => (i,fun _ => t i)) ⟨fun _ => rfl,ht,v⟩
  have p0 := (link 0 _ T.zero.small ev0).mp h0
  have tg : T L.Good (rep a) := .var (repGood a)
  have ef : E (bind L.Good Unit) (s+1) (unary F) := by
    have eq : Q = unary F := by
      funext z
      have m : (fun _ : Unit => z.2 ()) = z.2 := by funext i; cases i; rfl
      unfold unary F
      rw [m]
    exact eq ▸ hq
  obtain ⟨g,b,d⟩ := L.ind.pick tg ef
  have bg : L.Good g := b.map (u:=id) (B:=L.ctx) (fun _ h => h)
  let m := obj bg
  have em : Ev m g := ofMk bg
  have lm : m ≤ a := (em.le (self _)).mpr (L.u.every fun i => (d i).1)
  have best := L.u.mono p0 fun i hi => (d i).spec ⟨0,bot _,hi⟩
  have pm := (link m g bg em).mpr (L.u.mono best fun _ z => z.1)
  rcases atEnd lm with eq|lt
  · exact eq ▸ pm
  have p := (link (m+1) _ (Small.add bg T.one.small) (em.add ev1)).mp (step m pm)
  have z := ((em.add ev1).le (self a)).mp lt
  exact False.elim (L.u.impossible (L.u.mono (L.u.meet best (L.u.meet z p)) fun i hh =>
    strict _ (hh.1.2 _ hh.2.1 hh.2.2)))

theorem plainLink (L : System D I s) (V : Type) :
    Link L (plain L.K V) (plain D V)
      (fun x y => ∀ j, L.Good (fun i => y i j) ∧ Ev (x j) (fun i => y i j)) where
  pull _ _ e := by rintro _ ⟨j,rfl⟩; exact (e j).1
  out := by rintro _ ⟨j,rfl⟩; exact ⟨_,⟨j,rfl⟩,fun _ _ h => (h j).2⟩
  back := by rintro _ ⟨j,rfl⟩; exact ⟨_,⟨j,rfl⟩,fun _ _ h => (h j).2⟩
end
end FiniteBasis.BA.System
