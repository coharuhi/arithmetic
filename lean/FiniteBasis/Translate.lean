import FiniteBasis.Representation
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}
variable {p : X → Y} {ok : X → Prop}

variable {a b : Y → D} {F : Ext Y V D → Prop} {G : Ext Y W D → Prop}
def group (a b : Y → D) (F : Ext Y V D → Prop) (G : Ext Y W D → Prop)
    (z : Ext Y (Sum V W) D) :=
   (Box (a z.1) (left z).2 ∧ F (left z)) ∧ (Box (b z.1) (right z).2 ∧ G (right z))

theorem groupU [Few V] [Few W] (ta : T B a) (tb : T B b)
    (hf : U (bind B V) r F) (hg : U (bind B W) r G) :
    U (bind B (Sum V W)) r (group a b F G) :=
  (((U.box (v:=Prod.snd) ta.wk (fun i => slot i)).and hf).sub fleft).and
    (((U.box (v:=Prod.snd) tb.wk (fun i => slot i)).and hg).sub fright)

theorem groupExists (hf : ∀ y, ∃ v, Box (a y) v ∧ F (y,v))
    (hg : ∀ y, ∃ w, Box (b y) w ∧ G (y,w)) (y : Y) :
    ∃ t, Box (a y + b y) t ∧ group a b F G (y,t) := by
  obtain ⟨v,hv,k⟩ := hf y
  obtain ⟨w,hw,l⟩ := hg y
  refine ⟨Sum.elim v w,?_,⟨hv,k⟩,⟨hw,l⟩⟩
  rintro (i|i)
  · exact trans (hv i) (addL _ _)
  · exact trans (hw i) (addR _ _)

theorem Rep.binary (hp : Rep C B p ok s P) (hq : Rep C B p ok s Q)
    (op : Prop → Prop → Prop)
    (join : ∀ {V : Type} {F G : Ext X V D → Prop},
      E (bind C V) (s+2) F → E (bind C V) (s+2) G →
      E (bind C V) (s+2) (fun z => op (F z) (G z))) :
    Rep C B p ok s (fun x => op (P x) (Q x)) := by
  obtain ⟨V,_,a,F,_,ta,hf,e,u,m⟩ := hp
  obtain ⟨W,_,b,G,_,tb,hg,d,v,n⟩ := hq
  refine ⟨Sum V W,inferInstance,_,_,_,ta.add tb,groupU ta tb hf hg,
    join (V:=Sum V W) (e.sub fleft) (d.sub fright),groupExists u v,?_⟩
  intro x t hx _ h
  exact Iff.of_eq (congrArg₂ op (propext (m x _ hx h.1.1 h.1.2))
    (propext (n x _ hx h.2.1 h.2.2)))

theorem Rep.neg (adj : Adjacent (s+1)) (h : IE D (s+1)) (scope : Scope C B p ok)
    (hp : Rep C B p ok s P) : Rep C B p ok s (fun x => ¬ P x) := by
  obtain ⟨V,_,a,F,_,ta,hf,e,u,m⟩ := hp
  have scope' := scope.extend (ta.sub scope.pull) V
  obtain ⟨W,_,b,G,_,tb,hg,d,v,n⟩ := complement adj h scope' e
  have sub : Sub (bind (bind C V) W) (bind C (Sum V W))
      (fun z => (left z,(right z).2)) :=
    fleft.pair (fun i => slot (V:=Sum V W) (.inr i))
  refine ⟨Sum V W,inferInstance,_,_,_,ta.add tb,groupU ta tb hf hg,
    d.sub sub,groupExists u v,?_⟩
  intro x t hx _ k
  exact (not_congr (m x _ hx k.1.1 k.1.2)).trans (n (left (x,t)) _ ⟨hx,k.1.1⟩ k.2.1 k.2.2)

theorem Rep.ex [Few V] {H : Ext X V D → Prop} (tf : T C f)
    (hp : Rep (bind C V) B (fun z => p z.1) (fun z => ok z.1 ∧ Box (f z.1) z.2) s H) :
    Rep C B p ok s (fun x => ∃ w, Box (f x) w ∧ H (x,w)) := by
  obtain ⟨W,_,a,F,_,ta,hf,e,u,m⟩ := hp
  refine ⟨W,inferInstance,_,_,_,ta,hf,E.ex tf.wk (e.sub crossSub),u,?_⟩
  intro x t hx ht k
  exact exists_congr fun w => and_congr_right fun hw => m (x,w) t ⟨hx,hw⟩ ht k

theorem translate (adj : Adjacent (s+1)) (h : IE D (s+1))
    (scope : Scope C B p ok) (e : E C r P) : Rep C B p ok s P := by
  induction e with
  | le t u => exact direct (E.le t u)
  | nle t u => exact direct (E.nle t u)
  | and _ _ a b => exact (a scope).binary (b scope) And (fun p q => p.and q)
  | or _ _ a b => exact (a scope).binary (b scope) Or (fun p q => p.or q)
  | neg _ a => exact (a scope).neg adj h scope
  | ex t _ a => exact Rep.ex t (a (scope.extend t _))

theorem globalLevel (adj : Adjacent (s+1)) (h : IE D (s+1)) (e : E C r P) :
    E C (s+4) P := by
  have scope : Scope C C id (fun _ => True) :=
    ⟨sid,fun _ k => ⟨_,.var k,fun _ _ => refl _⟩⟩
  obtain ⟨V,_,b,G,F,t,g,f,u,k⟩ := translate adj h scope e
  apply (E.ex t (g.next.and (f.lift (by omega)))).iff
  intro x
  constructor
  · rintro ⟨v,hv,y,z⟩
    exact (k x v trivial hv y).mpr z
  · intro l
    obtain ⟨v,hv,y⟩ := u x
    exact ⟨v,hv,y,(k x v trivial hv y).mp l⟩
end FiniteBasis.BA
