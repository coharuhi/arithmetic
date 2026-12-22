import FiniteBasis.Small
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}

theorem lineId : T (line D) id := .var (.inl rfl)
theorem lit (d : D) : T (line D) (fun _ => d) := .var (.inr ⟨d,rfl⟩)
def unary (P : X → D → Prop) (z : Ext X Unit D) := P z.1 (z.2 ())
theorem E.one {R : X → D → Prop} (hf : T C f) (h : E (bind C Unit) (r+1) (unary R)) :
    E C (r+1) (fun x => ∃ y, y ≤ f x ∧ R x y) :=
  (E.ex hf h).iff fun _ =>
    ⟨fun ⟨w,hw,k⟩ => ⟨w (),hw (),k⟩,fun ⟨y,hy,k⟩ => ⟨fun _ => y,fun _ => hy,k⟩⟩
theorem IE.less (h : IE D r) (k : s ≤ r) : IE D s := fun P a => h P (a.lift k)
theorem IE.max {H : D → Prop} (h : IE D (s+1)) (e : E (line D) (s+1) H)
    (b : D) (a : ∃ t, t ≤ b ∧ H t) :
    ∃ t, t ≤ b ∧ H t ∧ ∀ u, u ≤ b → H u → u ≤ t := by
  classical
  let R := fun x => ∃ y, y ≤ b ∧ x ≤ y ∧ H y
  have er : E (line D) (s+1) R := by
    refine E.one (lit b) (R:=fun x y => x ≤ y ∧ H y) ?_
    have m : Sub (line D) (bind (line D) Unit) (fun z => z.2 ()) := by
      rintro _ (rfl|⟨d,rfl⟩)
      · exact slot ()
      · exact (lit d).wk
    exact (E.le lineId.wk (slot ())).and (e.sub m)
  apply Classical.byContradiction
  intro bad
  obtain ⟨y,hy,ky⟩ := a
  have step : ∀ x, R x → R (x+1) := by
    rintro x ⟨u,hu,l,k⟩
    by_cases c : ∃ z, z ≤ b ∧ u+1 ≤ z ∧ H z
    · obtain ⟨z,hz,n,m⟩ := c
      exact ⟨z,hz,trans (up l) n,m⟩
    · exact False.elim (bad ⟨u,hu,k,fun z hz m =>
        (dich z u).resolve_right fun n => c ⟨z,hz,n,m⟩⟩)
  obtain ⟨z,le,k,_⟩ := h R er ⟨y,hy,bot _,ky⟩ step (b+1)
  exact strict b (trans k le)

def Greatest (b : D) (H : D → Prop) (y : D) :=
  y ≤ b ∧ (y = 0 ∨ H y) ∧ ¬ ∃ z, z ≤ b ∧ ¬ z ≤ y ∧ H z

theorem Greatest.spec {b y : D} {H : D → Prop} (h : Greatest b H y)
    (a : ∃ z, z ≤ b ∧ H z) : H y ∧ ∀ z, z ≤ b → H z → z ≤ y := by
  have m : ∀ z, z ≤ b → H z → z ≤ y :=
    fun z e k => Classical.byContradiction fun n => h.2.2 ⟨z,e,n,k⟩
  refine ⟨?_,m⟩
  rcases h.2.1 with h0|hk
  · obtain ⟨z,e,k⟩ := a
    have eq := anti (m z e k) (by rw [h0]; exact bot _)
    exact eq ▸ k
  · exact hk
theorem Greatest.unique {b y z : D} {H : D → Prop} (h : Greatest b H y)
    (k : Greatest b H z) : y = z := by
  have aux : ∀ a c, Greatest b H a → Greatest b H c → a ≤ c := by
    intro a c p q
    rcases p.2.1 with e|m
    · rw [e]; exact bot _
    · exact Classical.byContradiction fun n => q.2.2 ⟨a,p.1,n,m⟩
  exact anti (aux y z h k) (aux z y k h)

theorem IE.pick (h : IE D (s+1)) {R : X → D → Prop} (hf : T C f)
    (hr : E (bind C Unit) (s+1) (unary R)) :
    ∃ g, Small C (s+1) g ∧ ∀ x, Greatest (f x) (R x) (g x) := by
  classical
  have total : ∀ x, ∃ y, Greatest (f x) (R x) y := by
    intro x
    have c : Sub C (line D) (fun _ => x) := fun _ _ => lit _
    have a : E (line D) (s+1) (R x) :=
      hr.sub (c.pair (v:=fun y _ => y) fun _ => lineId)
    by_cases ex : ∃ z, z ≤ f x ∧ R x z
    · obtain ⟨z,l,m,k⟩ := h.max a _ ex
      exact ⟨z,l,.inr m,fun ⟨y,e,n,p⟩ => n (k y e p)⟩
    · exact ⟨0,bot _,.inl rfl,fun ⟨y,e,_,p⟩ => ex ⟨y,e,p⟩⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice total
  let A := bind C Unit
  have l : E A (s+1) (fun z => ∃ y, y ≤ f z.1 ∧ ¬ y ≤ z.2 () ∧ R z.1 y) := by
    have k : Sub A (bind A Unit) (fun z => (z.1.1,z.2)) :=
      (proj.comp proj).pair fun i => slot i
    exact E.one hf.wk (R:=fun z y => ¬ y ≤ z.2 () ∧ R z.1 y)
      ((E.nle (slot ()) (slot ()).wk).and (hr.sub k))
  have a : E A (s+2) (fun z => Greatest (f z.1) (R z.1) (z.2 ())) :=
    (E.le (slot ()) hf.wk).and (((E.eq (slot ()) T.zero).or hr.up).and l.neg)
  refine ⟨g,⟨⟨_,hf,fun x => (hg x).1⟩,a.iff ?_⟩,hg⟩
  exact fun z => ⟨fun k => k.unique (hg _),fun e => (show z.2 () = g z.1 from e).symm ▸ hg z.1⟩

theorem IE.tuple (h : IE D (s+1)) [Few V] {R : Ext X V D → Prop}
    (hf : T C f) (hr : E (bind C V) (s+1) R) :
    ∃ a : X → V → D, (∀ i, Small C (s+1) (fun x => a x i)) ∧
      ∀ x, (∃ w, Box (f x) w ∧ R (x,w)) → Box (f x) (a x) ∧ R (x,a x) := by
  classical
  let sol := fun x w => Box (f x) w ∧ R (x,w)
  have aux : ∀ l : List V, ∃ a : X → V → D, (∀ i, Small C (s+1) (fun x => a x i)) ∧
      ∀ x, (∃ w, sol x w) → ∃ w, sol x w ∧ ∀ i ∈ l, w i = a x i := by
    intro l
    induction l with
    | nil =>
      exact ⟨fun _ _ => 0,fun _ => T.zero.small,fun _ ⟨w,p⟩ => ⟨w,p,by simp⟩⟩
    | cons j l ih =>
      obtain ⟨a,ha,ka⟩ := ih
      let F := fun z : Ext X V D => fun y =>
        ∃ w, Box (f z.1) w ∧ R (z.1,w) ∧ w j = y ∧ ∀ i, i ∈ l → w i = z.2 i
      let A := bind (bind C V) Unit
      have fr : E A (s+1) (unary F) := by
        have m : Sub (bind C V) (bind A V) (fun z => (z.1.1.1,z.2)) :=
          ((proj.comp proj).comp proj).pair fun i => slot i
        have eqs : E (bind A V) (s+1) (fun z => ∀ i, i ∈ l → z.2 i = z.1.1.2 i) := by
          apply E.all (p:=fun i (z : Ext (Ext (Ext X V D) Unit D) V D) =>
            i ∈ l → z.2 i = z.1.1.2 i)
          intro i
          by_cases e : i ∈ l
          · exact (E.eq (slot i) (slot i).wk.wk).iff fun _ => by simp [e]
          · exact E.top.iff fun _ => by simp [e]
        exact .ex hf.wk.wk ((hr.sub m).and ((E.eq (slot j) (slot ()).wk).and eqs))
      obtain ⟨g,hg,kg⟩ := h.pick hf.wk fr
      let b := fun x i => if i = j then g (x,a x) else a x i
      have sm : ∀ i, Small C (s+1) (fun x => b x i) := by
        intro i
        by_cases e : i = j
        · simp only [b,e,ite_true]
          exact hg.map (sid.sm.pair (v:=a) ha)
        · simp only [b,e,ite_false]; exact ha i
      refine ⟨b,sm,?_⟩
      intro x ex
      obtain ⟨w,⟨hw,k⟩,p⟩ := ka x ex
      obtain ⟨⟨y,hy,m,d,e⟩,_⟩ := (kg (x,a x)).spec
        ⟨w j,hw j,w,hw,k,rfl,fun i hi => p i hi⟩
      refine ⟨y,⟨hy,m⟩,?_⟩
      intro i hi
      by_cases q : i = j
      · simpa only [b,q,ite_true] using d
      · simpa only [b,q,ite_false] using e i ((List.mem_cons.mp hi).resolve_left q)
  obtain ⟨l,hl⟩ := Few.cover (V:=V)
  obtain ⟨a,ha,k⟩ := aux l
  refine ⟨a,ha,?_⟩
  intro x ex
  obtain ⟨w,hw,e⟩ := k x ex
  exact (funext fun i => e i (hl i) : w = a x) ▸ hw
end FiniteBasis.BA
