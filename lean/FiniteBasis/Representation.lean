import FiniteBasis.Complexity
/-! An outside context Y bounds all assignments in a fibre of X.
Advice is chosen on Y alone, before the inner assignment is supplied. -/
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}
variable {p : X → Y} {ok : X → Prop}

theorem reindex [Nonempty X] {H : Ext X W D → Prop} (h : U (bind C W) r H) :
    ∃ (V : Type) (_ : Few V) (q : X → V → D) (R : Ext (V → D) W D → Prop),
      Params C q ∧ U (bind (plain D V) W) r R ∧
        ∀ x w, H (x,w) ↔ R (q x,w) := by
  let O : Ctx D X := fun _ => False
  have a : Factors C O C id id := fun _ k => paramFT k
  obtain ⟨V,i,q,Q,hq,e,k⟩ := E.factor (R:=fun z => ¬ H z) h (a.more (V:=W))
  let x0 := Classical.choice (inferInstance : Nonempty X)
  let m := fun z : Ext (V → D) W D => ((x0,z.2),z.1)
  have f : Sub (bind (bind O W) V) (bind (plain D V) W) m := by
    refine Sub.pair (C:=bind O W) (B:=bind (plain D V) W) (u:=fun z => (x0,z.2)) (v:=Prod.fst) ?_ ?_
    · exact (Sub.pair (C:=O) (B:=bind (plain D V) W) (u:=fun _ => x0) (v:=Prod.snd) (fun _ z => False.elim z) fun j => slot j)
    · exact fun j => (T.var (C:=plain D V) ⟨j,rfl⟩).wk
  refine ⟨V,i,q,fun z => ¬ Q (m z),hq,(e.sub f).co,?_⟩
  intro x w
  have ez : ¬ H (x,w) ↔ Q ((x,w),q x) := Iff.of_eq (congrFun k (x,w))
  have same : Same (bind (bind O W) V) ((x,w),q x) (m (q x,w)) :=
    ((show Same O x x0 from fun _ z => False.elim z).more w).more _
  have g := ez.trans (e.same same)
  exact by simpa using not_congr g

structure Scope (C : Ctx D X) (B : Ctx D Y) (p : X → Y) (ok : X → Prop) : Prop where
  pull : Sub B C p
  bounded : ∀ t, C t → ∃ b, T B b ∧ ∀ x, ok x → t x ≤ b (p x)

theorem Scope.term (a : Scope C B p ok) (h : T C f) :
    ∃ b, T B b ∧ ∀ x, ok x → f x ≤ b (p x) := by
  induction h with
  | var k => exact a.bounded _ k
  | zero => exact ⟨_,.zero,fun _ _ => refl _⟩
  | one => exact ⟨_,.one,fun _ _ => refl _⟩
  | add _ _ h k =>
    obtain ⟨_,ha,aa⟩ := h
    obtain ⟨_,hb,bb⟩ := k
    exact ⟨_,ha.add hb,fun x hx => addMono (aa x hx) (bb x hx)⟩
  | mul _ _ h k =>
    obtain ⟨_,ha,aa⟩ := h
    obtain ⟨_,hb,bb⟩ := k
    exact ⟨_,ha.mul hb,fun x hx => mulMono (aa x hx) (bb x hx)⟩
theorem Scope.coords [Few V] (a : Scope C B p ok) {q : X → V → D} (h : Params C q) :
    ∃ b, T B b ∧ ∀ x, ok x → Box (b (p x)) (q x) := by
  obtain ⟨l,hl⟩ := Few.cover (V:=V)
  suffices d : ∃ b, T B b ∧ ∀ x, ok x → ∀ i ∈ l, q x i ≤ b (p x) by
    obtain ⟨b,t,k⟩ := d
    exact ⟨_,t,fun x e i => k x e i (hl i)⟩
  clear hl
  induction l with
  | nil => exact ⟨_,.zero,by simp⟩
  | cons i l ih =>
    obtain ⟨b,t,k⟩ := a.bounded _ (h i)
    obtain ⟨c,u,d⟩ := ih
    refine ⟨_,t.add u,?_⟩
    intro x e j m
    rcases List.mem_cons.mp m with rfl|g
    · exact trans (k x e) (addL _ _)
    · exact trans (d x e j g) (addR _ _)
theorem Scope.extend (a : Scope C B p ok) (t : T C f) (V : Type) :
    Scope (bind C V) B (fun z => p z.1) (fun z => ok z.1 ∧ Box (f z.1) z.2) where
  pull := a.pull.comp proj
  bounded := by
    rintro _ (⟨g,b,rfl⟩|⟨i,rfl⟩)
    · obtain ⟨_,c,k⟩ := a.bounded _ b
      exact ⟨_,c,fun z e => k z.1 e.1⟩
    · obtain ⟨_,c,k⟩ := a.term t
      exact ⟨_,c,fun z e => trans (e.2 i) (k _ e.1)⟩

def Rep (C : Ctx D X) (B : Ctx D Y) (p : X → Y) (ok : X → Prop) (s : Nat) (P : X → Prop) :=
  ∃ (V : Type) (_ : Few V) (b : Y → D) (good : Ext Y V D → Prop) (F : Ext X V D → Prop),
    T B b ∧ U (bind B V) (s+3) good ∧ E (bind C V) (s+2) F ∧
    (∀ y, ∃ v, Box (b y) v ∧ good (y,v)) ∧
    ∀ x v, ok x → Box (b (p x)) v → good (p x,v) → (P x ↔ F (x,v))
theorem direct (e : E C (s+2) P) : Rep C B p ok s P :=
  ⟨Unit,inferInstance,_,fun _ => True,_,T.zero,E.top.openU,e.wk,
    fun _ => ⟨fun _ => 0,fun _ => refl _,trivial⟩,fun _ _ _ _ _ => Iff.rfl⟩

theorem complement (adj : Adjacent (s+1)) (h : IE D (s+1))
    (scope : Scope C B p ok) (e : E C (s+2) P) :
    Rep C B p ok s (fun x => ¬ P x) := by
  classical
  by_cases ne : Nonempty X
  case neg =>
    exact direct (E.top.iff fun x => False.elim (ne ⟨x⟩))
  obtain ⟨W,i,f,H,t,a,k⟩ := e.pack
  have guarded := (U.box (v:=Prod.snd) t.wk (fun i : W => slot i)).and a
  obtain ⟨V,j,q,R,hq,hr,g⟩ := reindex guarded
  obtain ⟨b,tb,hb⟩ := scope.term t
  obtain ⟨c,tc,hc⟩ := scope.coords hq
  let d := fun y => b y + c y
  have td : T B d := tb.add tc
  obtain ⟨m,hm,G,rules,wins⟩ := Play.extract adj h hr
  let good := fun z : Ext Y (Play.Advice m V) D => Play.admiss R G (d z.1) z.2
  let F := fun z : Ext X (Play.Advice m V) D => Play.testNo R G (d (p z.1)) z.2 (q z.1)
  refine ⟨Play.Advice m V,inferInstance,_,good,F,td.add (T.numeral m),
    Play.admissU hr rules td.wk (a:=Prod.snd) (fun i => slot i),
    Play.testE hr rules (td.sub scope.pull).wk (a:=Prod.snd) (fun i => slot i)
      (q:=fun z => q z.1) (fun i => (T.var (hq i)).wk),
    fun y => Play.hasAdvice rules hm wins _,?_⟩
  intro x v hx _ hv
  have bq : Box (d (p x)) (q x) := fun i => trans (hc x hx i) (addR _ _)
  have eq : P x ↔ ∃ w, Box (d (p x)) w ∧ R (q x,w) := by
    rw [k]
    exact ⟨fun ⟨w,u,l⟩ => ⟨w,fun i => trans (u i) (trans (hb x hx) (addL _ _)),
      (g x w).mp ⟨u,l⟩⟩,fun ⟨w,_,l⟩ => ⟨w,(g x w).mpr l⟩⟩
  exact (not_congr eq).trans (Play.cert rules hv bq)
end FiniteBasis.BA
