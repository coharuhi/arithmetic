import FiniteBasis.Normal
/-! A finite parameter lemma for arbitrary contexts. The additional
columns come from a family on I and are independent of new bound variables. -/
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}
theorem congrArg₂ {A B C : Type} (f : A → B → C) {x y : A} {a b : B} (h : x=y) (k : a=b) : f x a = f y b := by rw [h,k]

variable {I : Type} {A : (I → D) → Prop} {p : X → I} {u : X → Y}
def Params (A : (I → D) → Prop) (a : I → V → D) := ∀ i, A (fun x => a x i)
def para (p : X → I) (a : I → V → D) (x : X) := (x,a (p x))
def join (a : I → V → D) (b : I → W → D) := fun i => Sum.elim (a i) (b i)
omit [Ar D] in
theorem Params.joined {a : I → V → D} {b : I → W → D} (h : Params A a) (k : Params A b) :
    Params A (join a b) := by rintro (v|w); exact h v; exact k w
def left (z : Ext X (Sum V W) D) := (z.1,fun i : V => z.2 (.inl i))
def right (z : Ext X (Sum V W) D) := (z.1,fun i : W => z.2 (.inr i))
theorem fleft : Sub (bind C V) (bind C (Sum V W)) left :=
  proj.pair fun i => slot (V:=Sum V W) (.inl i)
theorem fright : Sub (bind C W) (bind C (Sum V W)) right :=
  proj.pair fun i => slot (V:=Sum V W) (.inr i)

def FT (C : Ctx D X) (A : (I → D) → Prop) (p : X → I) (f : X → D) :=
  ∃ (V : Type) (_ : Few V) (a : I → V → D) (g : Ext X V D → D),
    Params A a ∧ T (bind C V) g ∧ f = fun x => g (para p a x)

def FE (C : Ctx D X) (A : (I → D) → Prop) (p : X → I) (r : Nat) (P : X → Prop) :=
  ∃ (V : Type) (_ : Few V) (a : I → V → D) (Q : Ext X V D → Prop),
    Params A a ∧ E (bind C V) r Q ∧ P = fun x => Q (para p a x)

theorem T.ft (h : T C f) : FT C A p f :=
  ⟨Empty,inferInstance,(fun _ e => nomatch e),_,(fun e => nomatch e),h.wk,rfl⟩
theorem paramFT {t : I → D} (h : A t) : FT C A p (fun x => t (p x)) :=
  ⟨Unit,inferInstance,fun i _ => t i,_,fun _ => h,slot (),rfl⟩

def Factors (B : Ctx D Y) (C : Ctx D X) (A : (I → D) → Prop) (p : X → I) (u : X → Y) :=
  ∀ t, B t → FT C A p (fun x => t (u x))
theorem T.factor {t : Y → D} (h : T B t) (k : Factors B C A p u) :
    FT C A p (fun x => t (u x)) := by
  induction h with
  | var a => exact k _ a
  | zero => exact T.zero.ft
  | one => exact T.one.ft
  | add _ _ h g =>
    obtain ⟨V,_,a,_,ha,hf,ef⟩ := h
    obtain ⟨W,_,b,_,hb,hg,eg⟩ := g
    refine ⟨Sum V W,inferInstance,_,_,ha.joined hb,(hf.sub fleft).add (hg.sub fright),?_⟩
    exact congrArg₂ (fun d e : X → D => fun x => d x + e x) ef eg
  | mul _ _ h g =>
    obtain ⟨V,_,a,_,ha,hf,ef⟩ := h
    obtain ⟨W,_,b,_,hb,hg,eg⟩ := g
    refine ⟨Sum V W,inferInstance,_,_,ha.joined hb,(hf.sub fleft).mul (hg.sub fright),?_⟩
    exact congrArg₂ (fun d e : X → D => fun x => d x * e x) ef eg

def crossing (z : Ext (Ext X V D) W D) : Ext (Ext X W D) V D := ((z.1.1,z.2),z.1.2)
theorem crossSub : Sub (bind (bind C W) V) (bind (bind C V) W) crossing :=
  ((proj.comp proj).pair (fun i => slot i)).pair fun i => (slot i).wk
theorem Factors.more (h : Factors B C A p u) :
    Factors (bind B V) (bind C V) A (fun z => p z.1) (fun z => (u z.1,z.2)) := by
  rintro _ (⟨t,ht,rfl⟩|⟨i,rfl⟩)
  · obtain ⟨W,_,a,_,ha,hf,ef⟩ := h _ ht
    refine ⟨W,inferInstance,_,_,ha,hf.sub ((proj.comp proj).pair fun i => slot i),?_⟩
    exact congrArg (fun d : X → D => fun z : Ext X V D => d z.1) ef
  · exact (slot i).ft

theorem E.factor {R : Y → Prop} (h : E B r R) (k : Factors B C A p u) :
    FE C A p r (fun x => R (u x)) := by
  induction h generalizing X with
  | le a b =>
    obtain ⟨V,_,_,_,ha,hf,ef⟩ := a.factor k
    obtain ⟨W,_,_,_,hb,hg,eg⟩ := b.factor k
    refine ⟨Sum V W,inferInstance,_,_,ha.joined hb,E.le (hf.sub fleft) (hg.sub fright),?_⟩
    exact congrArg₂ (fun d e : X → D => fun x => d x ≤ e x) ef eg
  | nle a b =>
    obtain ⟨V,_,_,_,ha,hf,ef⟩ := a.factor k
    obtain ⟨W,_,_,_,hb,hg,eg⟩ := b.factor k
    refine ⟨Sum V W,inferInstance,_,_,ha.joined hb,E.nle (hf.sub fleft) (hg.sub fright),?_⟩
    exact congrArg₂ (fun d e : X → D => fun x => ¬ d x ≤ e x) ef eg
  | and _ _ a b =>
    obtain ⟨V,_,_,_,ha,hf,ef⟩ := a k
    obtain ⟨W,_,_,_,hb,hg,eg⟩ := b k
    refine ⟨Sum V W,inferInstance,_,_,ha.joined hb,(hf.sub fleft).and (hg.sub fright),?_⟩
    exact congrArg₂ (fun d e : X → Prop => fun x => d x ∧ e x) ef eg
  | or _ _ a b =>
    obtain ⟨V,_,_,_,ha,hf,ef⟩ := a k
    obtain ⟨W,_,_,_,hb,hg,eg⟩ := b k
    refine ⟨Sum V W,inferInstance,_,_,ha.joined hb,(hf.sub fleft).or (hg.sub fright),?_⟩
    exact congrArg₂ (fun d e : X → Prop => fun x => d x ∨ e x) ef eg
  | neg _ a =>
    obtain ⟨V,_,_,_,ha,hf,ef⟩ := a k
    exact ⟨V,inferInstance,_,_,ha,hf.neg,congrArg (fun d : X → Prop => fun x => ¬d x) ef⟩
  | @ex Y L _ B t r R ht _ a =>
    obtain ⟨V,_,_,_,ha,hf,ef⟩ := ht.factor k
    obtain ⟨W,_,_,H,hb,hg,eg⟩ := a (k.more (V:=L))
    have m : Sub (bind (bind C L) W) (bind (bind C (Sum V W)) L)
        (fun z => ((z.1.1,z.2),(right z.1).2)) :=
      crossSub.comp ((fright.comp proj).pair (fun i => slot i))
    refine ⟨Sum V W,inferInstance,_,_,ha.joined hb,E.ex (hf.sub fleft) (hg.sub m),?_⟩
    exact congrArg₂ (fun (d : X → D) (e : Ext X L D → Prop) =>
      fun x => ∃ w, Box (d x) w ∧ e (x,w)) ef eg
end FiniteBasis.BA
