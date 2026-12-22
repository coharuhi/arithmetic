import FiniteBasis.Language
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}

theorem T.major {u : Y → X} {p : Y → Prop}
    (h : T C f) (a : ∀ t, C t → ∃ b, T B b ∧ ∀ y, p y → t (u y) ≤ b y) :
    ∃ b, T B b ∧ ∀ y, p y → f (u y) ≤ b y := by
  induction h with
  | var k => exact a _ k
  | zero => exact ⟨_,.zero,fun _ _ => refl _⟩
  | one => exact ⟨_,.one,fun _ _ => refl _⟩
  | add _ _ h k =>
    obtain ⟨_,ha,aa⟩ := h
    obtain ⟨_,hb,bb⟩ := k
    exact ⟨_,ha.add hb,fun y hy => addMono (aa y hy) (bb y hy)⟩
  | mul _ _ h k =>
    obtain ⟨_,ha,aa⟩ := h
    obtain ⟨_,hb,bb⟩ := k
    exact ⟨_,ha.mul hb,fun y hy => mulMono (aa y hy) (bb y hy)⟩

theorem T.bound {t : Ext X V D → D} (h : T (bind C V) t) (k : T C f) :
    ∃ b, T C b ∧ ∀ x w, Box (f x) w → t (x,w) ≤ b x := by
  induction h with
  | var h =>
    rcases h with ⟨g,a,rfl⟩|⟨i,rfl⟩
    · exact ⟨g,.var a,fun _ _ _ => refl _⟩
    · exact ⟨_,k,fun _ _ hw => hw i⟩
  | zero => exact ⟨_,.zero,fun _ _ _ => refl _⟩
  | one => exact ⟨_,.one,fun _ _ _ => refl _⟩
  | add _ _ h k =>
    obtain ⟨_,ha,aa⟩ := h
    obtain ⟨_,hb,bb⟩ := k
    exact ⟨_,ha.add hb,fun x w hw => addMono (aa x w hw) (bb x w hw)⟩
  | mul _ _ h k =>
    obtain ⟨_,ha,aa⟩ := h
    obtain ⟨_,hb,bb⟩ := k
    exact ⟨_,ha.mul hb,fun x w hw => mulMono (aa x w hw) (bb x w hw)⟩

theorem E.dual0 (a : E C r P) (h : r = 0) : U C r P := by
  induction a with
  | le a b => exact E.nle a b
  | nle a b => exact (E.le a b).iff fun _ => by simp
  | and _ _ a b => exact (E.or (a h) (b h)).iff fun _ => by grind
  | or _ _ a b => exact (E.and (a h) (b h)).iff fun _ => by simp
  | neg | ex => contradiction

theorem U.and (a : U C r P) (b : U C r Q) : U C r (fun x => P x ∧ Q x) :=
  (E.or a b).iff fun _ => by grind
theorem U.or (a : U C r P) (b : U C r Q) : U C r (fun x => P x ∨ Q x) :=
  (E.and a b).iff fun _ => by simp
theorem U.sub {u : Y → X} (a : U C r P) (h : Sub C B u) :
    U B r (fun y => P (u y)) := E.sub (P:=fun x => ¬ P x) a h
theorem U.lift (a : U C r P) (h : r ≤ s) : U C s P := E.lift a h
theorem U.iff (a : U C r P) (h : ∀ x, P x ↔ Q x) : U C r Q :=
  E.iff a fun x => not_congr (h x)
theorem U.next (a : U C r P) : E C (r+1) P :=
  (E.neg a).iff fun _ => by simp
theorem E.openU (a : E C 0 P) : U C r P := (a.dual0 rfl).lift (Nat.zero_le _)
theorem U.box [Few V] {v : X → V → D} (a : T C f) (b : ∀ i, T C (fun x => v x i)) :
    U C r (fun x => Box (f x) (v x)) := (E.box a b).openU

def Pack (C : Ctx D X) (r : Nat) (P : X → Prop) :=
  ∃ (V : Type) (_ : Few V) (b : X → D) (R : Ext X V D → Prop),
    T C b ∧ U (bind C V) r R ∧ ∀ x, P x ↔ ∃ w, Box (b x) w ∧ R (x,w)

theorem U.pack (h : U C r P) : Pack C r P :=
  ⟨Unit,inferInstance,_,fun z => P z.1,.zero,h.sub proj,fun _ =>
    ⟨fun a => ⟨fun _ => 0,fun _ => refl _,a⟩,fun ⟨_,_,a⟩ => a⟩⟩

theorem Pack.merge (a : Pack C r P) (b : Pack C r Q) (t : Bool) :
    Pack C r (fun x => if t then P x ∧ Q x else P x ∨ Q x) := by
  obtain ⟨V,hV,f,R,hf,hR,u⟩ := a
  obtain ⟨W,hW,g,S,hg,hS,v⟩ := b
  let A := bind C (Sum V W)
  let l := fun z : Ext X (Sum V W) D => (z.1,fun i : V => z.2 (.inl i))
  let m := fun z : Ext X (Sum V W) D => (z.1,fun i : W => z.2 (.inr i))
  have hl : Sub (bind C V) A l := proj.pair (fun i => slot (V:=Sum V W) (Sum.inl i))
  have hm : Sub (bind C W) A m := proj.pair (fun i => slot (V:=Sum V W) (Sum.inr i))
  let F := fun z => Box (f (l z).1) (l z).2 ∧ R (l z)
  let G := fun z => Box (g (m z).1) (m z).2 ∧ S (m z)
  have p : U A r F := (U.box (v:=fun z => (l z).2) hf.wk
    (fun i => slot (V:=Sum V W) (Sum.inl i))).and (hR.sub hl)
  have q : U A r G := (U.box (v:=fun z => (m z).2) hg.wk
    (fun i => slot (V:=Sum V W) (Sum.inr i))).and (hS.sub hm)
  refine ⟨Sum V W,inferInstance,_,fun z => if t then F z ∧ G z else F z ∨ G z,
    hf.add hg,?_,?_⟩
  · cases t
    · exact p.or q
    · exact p.and q
  intro x
  simp only [u,v]
  have fit (w : V → D) (y : W → D) (a : Box (f x) w) (b : Box (g x) y) :
      Box (f x + g x) (Sum.elim w y) := by
    rintro (i|i)
    · exact trans (a i) (addL _ _)
    · exact trans (b i) (addR _ _)
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · constructor
    · rintro (⟨w,hw,h⟩|⟨y,hy,h⟩)
      · exact ⟨_, fit w (fun _ => 0) hw (fun _ => bot _), .inl ⟨hw,h⟩⟩
      · exact ⟨_, fit (fun _ => 0) y (fun _ => bot _) hy, .inr ⟨hy,h⟩⟩
    · rintro ⟨w,_,a|b⟩
      · exact .inl ⟨_,a.1,a.2⟩
      · exact .inr ⟨_,b.1,b.2⟩
  · constructor
    · rintro ⟨⟨w,hw,h⟩,⟨y,hy,k⟩⟩
      exact ⟨_,fit w y hw hy,⟨hw,h⟩,⟨hy,k⟩⟩
    · rintro ⟨w,_,a,b⟩
      exact ⟨⟨_,a.1,a.2⟩,⟨_,b.1,b.2⟩⟩

theorem Pack.ex [Few V] {R : Ext X V D → Prop} (hf : T C f)
    (a : Pack (bind C V) r R) :
    Pack C r (fun x => ∃ w, Box (f x) w ∧ R (x,w)) := by
  obtain ⟨W,hW,g,S,hg,hS,v⟩ := a
  obtain ⟨b,hb,k⟩ := hg.bound hf
  let A := bind C (Sum V W)
  let l := fun z : Ext X (Sum V W) D => (z.1,fun i : V => z.2 (.inl i))
  let m := fun z : Ext X (Sum V W) D => (l z,fun i : W => z.2 (.inr i))
  have hl : Sub (bind C V) A l := proj.pair (fun i => slot (V:=Sum V W) (Sum.inl i))
  have hm : Sub (bind (bind C V) W) A m := hl.pair (fun i => slot (V:=Sum V W) (Sum.inr i))
  have p : U A r (fun z => Box (f z.1) (l z).2) :=
    U.box hf.wk (fun i => slot (V:=Sum V W) (Sum.inl i))
  have q : U A r (fun z => Box (g (l z)) (m z).2) :=
    U.box (hg.sub hl) (fun i => slot (V:=Sum V W) (Sum.inr i))
  refine ⟨Sum V W,inferInstance,_,_,hf.add hb,p.and (q.and (hS.sub hm)),?_⟩
  intro x
  constructor
  · rintro ⟨w,hw,hr⟩
    obtain ⟨y,hy,h⟩ := (v _).mp hr
    refine ⟨Sum.elim w y,?_,hw,hy,h⟩
    rintro (i|i)
    · exact trans (hw i) (addL _ _)
    · exact trans (hy i) (trans (k x w hw) (addR _ _))
  · rintro ⟨w,_,hw,hy,h⟩
    exact ⟨_,hw,(v _).mpr ⟨_,hy,h⟩⟩

theorem E.packAux (h : E C s P) (e : s = r+1) : Pack C r P := by
  induction h with
  | le a b => exact (E.le a b).openU.pack
  | nle a b => exact (E.nle a b).openU.pack
  | and _ _ a b => exact (a e).merge (b e) true
  | or _ _ a b => exact (a e).merge (b e) Bool.false
  | neg h _ =>
    cases Nat.succ.inj e
    exact U.pack (E.iff h fun _ => by simp)
  | ex t _ ih => exact Pack.ex t (ih e)
theorem E.pack (h : E C (r+1) P) : Pack C r P := h.packAux rfl
end FiniteBasis.BA
