import FiniteBasis.Factor

/-! Term-bounded total functions with an E_(r+1) graph.
A graph can be put in front of an entire test, including negated subformulas. -/
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}

def Graph (f : X → D) (z : Ext X Unit D) := z.2 () = f z.1
def Small (C : Ctx D X) (r : Nat) (f : X → D) :=
  (∃ b, T C b ∧ ∀ x, f x ≤ b x) ∧ E (bind C Unit) (r+1) (Graph f)

def MapS (C : Ctx D X) (B : Ctx D Y) (r : Nat) (u : Y → X) :=
  ∀ t, C t → Small B r (fun y => t (u y))
theorem T.small (h : T C f) : Small C r f :=
  ⟨⟨_,h,fun _ => refl _⟩,E.eq (slot ()) h.wk⟩
theorem Sub.sm {u : Y → X} (h : Sub C B u) : MapS C B r u := fun _ a => (h _ a).small
theorem Small.sub {u : Y → X} (h : Small C r f) (a : Sub C B u) :
    Small B r (fun y => f (u y)) := by
  obtain ⟨⟨b,hb,k⟩,g⟩ := h
  have t : Sub (bind C Unit) (bind B Unit) (fun z => (u z.1,z.2)) :=
    (a.comp proj).pair fun i => slot i
  exact ⟨⟨_,hb.sub a,fun y => k (u y)⟩,g.sub t⟩

theorem finiteBound [Few V] {v : V → X → D}
    (h : ∀ i, ∃ b, T C b ∧ ∀ x, v i x ≤ b x) :
    ∃ b, T C b ∧ ∀ x i, v i x ≤ b x := by
  obtain ⟨l,hl⟩ := Few.cover (V:=V)
  suffices a : ∃ b, T C b ∧ ∀ x i, i ∈ l → v i x ≤ b x by
    obtain ⟨b,t,k⟩ := a
    exact ⟨b,t,fun x i => k x i (hl i)⟩
  clear hl
  induction l with
  | nil => exact ⟨_,.zero,by simp⟩
  | cons i l ih =>
    obtain ⟨a,ha,ka⟩ := h i
    obtain ⟨b,hb,kb⟩ := ih
    refine ⟨_,ha.add hb,?_⟩
    intro x j hj
    rcases List.mem_cons.mp hj with rfl|e
    · exact trans (ka x) (addL _ _)
    · exact trans (kb x j e) (addR _ _)

theorem Small.eval {u : Y → X} {v : Y → D} (h : Small C r f)
    (a : Sub C B u) (k : T B v) : E B (r+1) (fun y => v y = f (u y)) :=
  h.2.sub (a.pair (v:=fun y _ => v y) fun _ => k)

theorem inline [Few V] {w : X → V → D} {R : Ext X V D → Prop}
    (hw : ∀ i, Small C r (fun x => w x i)) (h : E (bind C V) (r+1) R) :
    E C (r+1) (fun x => R (x,w x)) := by
  obtain ⟨b,hb,k⟩ := finiteBound (v:=fun i x => w x i) fun i => (hw i).1
  have g : E (bind C V) (r+1) (fun z => ∀ i, z.2 i = w z.1 i) :=
    E.all (p:=fun i (z : Ext X V D) => z.2 i = w z.1 i) fun i => (hw i).eval proj (slot i)
  apply (E.ex hb (g.and h)).iff
  intro x
  constructor
  · rintro ⟨u,_,e,a⟩
    exact (funext e : u = w x) ▸ a
  · exact fun a => ⟨_,k x,fun _ => rfl,a⟩

theorem E.map {u : Y → X} (h : E C (r+1) P) (a : MapS C B r u) :
    E B (r+1) (fun y => P (u y)) := by
  obtain ⟨V,_,w,R,hw,hR,e⟩ := h.factor (C:=B) (p:=id) (A:=Small B r)
    (u:=u) (fun t ht => paramFT (a t ht))
  rw [e]
  exact inline (w:=w) hw hR

theorem MapS.pair {u : Y → X} {v : Y → V → D} (a : MapS C B r u)
    (b : ∀ i, Small B r (fun y => v y i)) : MapS (bind C V) B r (fun y => (u y,v y)) := by
  rintro _ (⟨g,h,rfl⟩|⟨i,rfl⟩)
  · exact a _ h
  · exact b _
theorem MapS.wk {u : Y → X} (a : MapS C B r u) :
    MapS C (bind B V) r (fun z => u z.1) := fun _ h => (a _ h).sub proj
theorem Small.map {u : Y → X} (h : Small C r f) (a : MapS C B r u) :
    Small B r (fun y => f (u y)) := by
  obtain ⟨⟨b,hb,k⟩,g⟩ := h
  obtain ⟨d,hd,l⟩ := hb.major (B:=B) (p:=fun _ => True) (u:=u)
    (fun t ht => by
      obtain ⟨_,e,q⟩ := (a _ ht).1
      exact ⟨_,e,fun y _ => q y⟩)
  have t : MapS (bind C Unit) (bind B Unit) r (fun z => (u z.1,z.2)) :=
    a.wk.pair fun i => (slot i).small
  exact ⟨⟨_,hd,fun y => trans (k _) (l y trivial)⟩,g.map t⟩
theorem Small.add (a : Small C r f) (b : Small C r g) :
    Small C r (fun x => f x + g x) := by
  have m : MapS (bind (bind C Unit) Unit) C r (fun x => ((x,fun _ => f x),fun _ => g x)) :=
    (sid.sm.pair fun _ => a).pair fun _ => b
  exact ((slot ()).wk.add (slot ())).small.map m
theorem Small.mul (a : Small C r f) (b : Small C r g) :
    Small C r (fun x => f x * g x) := by
  have m : MapS (bind (bind C Unit) Unit) C r (fun x => ((x,fun _ => f x),fun _ => g x)) :=
    (sid.sm.pair fun _ => a).pair fun _ => b
  exact ((slot ()).wk.mul (slot ())).small.map m
theorem Small.le (a : Small C r f) (b : Small C r g) : E C (r+1) (fun x => f x ≤ g x) := by
  have m : MapS (bind (bind C Unit) Unit) C r (fun x => ((x,fun _ => f x),fun _ => g x)) :=
    (sid.sm.pair fun _ => a).pair fun _ => b
  exact (E.le (slot ()).wk (slot ())).map m
theorem Small.nle (a : Small C r f) (b : Small C r g) : E C (r+1) (fun x => ¬ f x ≤ g x) := by
  have m : MapS (bind (bind C Unit) Unit) C r (fun x => ((x,fun _ => f x),fun _ => g x)) :=
    (sid.sm.pair fun _ => a).pair fun _ => b
  exact (E.nle (slot ()).wk (slot ())).map m
end FiniteBasis.BA
