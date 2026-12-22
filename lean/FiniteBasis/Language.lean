import Std

/-! Bounded arithmetic, presented by its semantics in an arbitrary model.
A context names the free variable columns on an arbitrary set of assignments.
Every derivation is finite. The index of E counts existential-first blocks. -/
namespace FiniteBasis.BA
open Lean.Grind
class Ar (D : Type) extends CommSemiring D, LE D where
  refl (x : D) : x ≤ x
  trans {x y z : D} : x ≤ y → y ≤ z → x ≤ z
  anti {x y : D} : x ≤ y → y ≤ x → x = y
  dich (x y : D) : x ≤ y ∨ y+1 ≤ x
  strict (x : D) : ¬ x+1 ≤ x
  bot (x : D) : 0 ≤ x
  addMono {x y z w : D} : x ≤ y → z ≤ w → x+z ≤ y+w
  mulMono {x y z w : D} : x ≤ y → z ≤ w → x*z ≤ y*w
  diff {x y : D} : x ≤ y → ∃ d, y = x+d
open Ar
instance : Ar Nat where
  refl := Nat.le_refl
  trans := Nat.le_trans
  anti := Nat.le_antisymm
  dich := by intros; omega
  strict := by intros; omega
  bot := Nat.zero_le
  addMono := Nat.add_le_add
  mulMono := Nat.mul_le_mul
  diff := fun h => Nat.exists_eq_add_of_le h

variable {D : Type} [Ar D] {x y z : D}
def num (D : Type) [Ar D] (n : Nat) : D := @NatCast.natCast D Semiring.natCast n
@[simp] theorem num0 : num D 0 = 0 := Semiring.natCast_zero
@[simp] theorem numS (n : Nat) : num D (n+1) = num D n + 1 := Semiring.natCast_succ _
theorem addL (x y : D) : x ≤ x+y := by
  simpa only [Semiring.add_zero] using addMono (refl x) (bot y)
theorem addR (x y : D) : y ≤ x+y := by rw [Semiring.add_comm]; exact addL _ _
theorem up (h : x ≤ y) : x+1 ≤ y+1 := addMono h (refl _)
theorem ltN (h : x+1 ≤ y) : ¬ y ≤ x := fun a => strict x (trans h a)
theorem nlt (h : ¬ x ≤ y) : y+1 ≤ x := (dich x y).resolve_left h
theorem down (h : x+1 ≤ y+1) : x ≤ y :=
  (dich x y).resolve_right (fun k => strict x (trans h k))
theorem ltWeak (h : x+1 ≤ y) : x ≤ y := trans (addL _ _) h
theorem atEnd (h : x ≤ y) : x = y ∨ x+1 ≤ y := (dich y x).imp_left (anti h)
theorem numLe {n m : Nat} (h : n ≤ m) : num D n ≤ num D m := by
  induction h with
  | refl => exact refl _
  | step h ih => rw [numS]; exact trans ih (addL _ _)
theorem initial {n : Nat} (h : x ≤ num D n) : ∃ k, k ≤ n ∧ x = num D k := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, anti h (by rw [num0]; exact bot _)⟩
  | succ n ih =>
    rcases atEnd h with e|l
    · exact ⟨_,Nat.le_refl _,e⟩
    rw [numS] at l
    obtain ⟨k,hk,hx⟩ := ih (down l)
    exact ⟨k,by omega,hx⟩

class Few (V : Type) : Prop where
  cover : ∃ l : List V, ∀ v, v ∈ l
instance (n : Nat) : Few (Fin n) := ⟨List.finRange n,List.mem_finRange⟩
instance : Few Unit := ⟨[()], by simp⟩
instance : Few Empty := ⟨[], fun e => nomatch e⟩
variable {X Y Z V W : Type}
instance [Few V] [Few W] : Few (Sum V W) where
  cover := by
    obtain ⟨l,h⟩ := Few.cover (V:=V)
    obtain ⟨k,g⟩ := Few.cover (V:=W)
    exact ⟨l.map .inl ++ k.map .inr, by rintro (v|w) <;> simp [h,g]⟩
instance [Few V] [Few W] : Few (V × W) where
  cover := by
    obtain ⟨l,h⟩ := Few.cover (V:=V)
    obtain ⟨k,g⟩ := Few.cover (V:=W)
    refine ⟨l.flatMap (fun v => k.map (Prod.mk v)), ?_⟩
    rintro ⟨v,w⟩
    exact List.mem_flatMap.mpr ⟨v,h v,List.mem_map.mpr ⟨w,g w,rfl⟩⟩

abbrev Ctx (D X : Type) := (X → D) → Prop
abbrev Ext (X V D : Type) := X × (V → D)
def bind (C : Ctx D X) (V : Type) : Ctx D (Ext X V D) :=
  fun f => (∃ g, C g ∧ f = fun x => g x.1) ∨ ∃ i, f = fun x => x.2 i
def line (D : Type) : Ctx D D := fun f => f = id ∨ ∃ c, f = fun _ => c
def plain (D V : Type) : Ctx D (V → D) := fun f => ∃ v, f = fun x => x v

inductive T (C : Ctx D X) : (X → D) → Prop
  | var {f} : C f → T C f
  | zero : T C (fun _ => 0)
  | one : T C (fun _ => 1)
  | add {f g} : T C f → T C g → T C (fun x => f x + g x)
  | mul {f g} : T C f → T C g → T C (fun x => f x * g x)

variable {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}
def Sub (C : Ctx D X) (B : Ctx D Y) (u : Y → X) : Prop :=
  ∀ f, C f → T B (fun y => f (u y))
theorem T.sub {u : Y → X} (h : T C f) (a : Sub C B u) : T B (fun y => f (u y)) := by
  induction h with
  | var h => exact a _ h
  | zero => exact .zero
  | one => exact .one
  | add _ _ p q => exact p.add q
  | mul _ _ p q => exact p.mul q
theorem proj : Sub C (bind C V) Prod.fst := fun f h => .var (.inl ⟨f,h,rfl⟩)
theorem T.wk (h : T C f) : T (bind C V) (fun x => f x.1) := h.sub proj
theorem slot (i : V) : T (bind C V) (fun x => x.2 i) := .var (.inr ⟨i,rfl⟩)
theorem T.numeral (n : Nat) : T C (fun _ => num D n) := by
  induction n with
  | zero => simp only [num0]; exact .zero
  | succ n ih => simp only [numS]; exact .add ih .one
theorem Sub.pair {u : Y → X} {v : Y → V → D} (a : Sub C B u)
    (b : ∀ i, T B (fun y => v y i)) : Sub (bind C V) B (fun y => (u y,v y)) := by
  rintro _ (⟨g,h,rfl⟩|⟨i,rfl⟩)
  · exact a _ h
  · exact b _
theorem Sub.comp {u : Y → X} {v : Z → Y} {A : Ctx D Z} (a : Sub C B u)
    (b : Sub B A v) : Sub C A (fun z => u (v z)) := fun _ h => (a _ h).sub b
theorem sid : Sub C C id := fun _ h => .var h

/-- All variables of a block range over one inclusive box. -/
def Box (b : D) (v : V → D) := ∀ i, v i ≤ b

inductive E : {X : Type} → Ctx D X → Nat → (X → Prop) → Prop
  | le {X : Type} {C : Ctx D X} {f g : X → D} {r : Nat} : T C f → T C g → E C r (fun x => f x ≤ g x)
  | nle {X : Type} {C : Ctx D X} {f g : X → D} {r : Nat} : T C f → T C g → E C r (fun x => ¬ f x ≤ g x)
  | and {X : Type} {C : Ctx D X} {P Q : X → Prop} {r : Nat} : E C r P → E C r Q → E C r (fun x => P x ∧ Q x)
  | or {X : Type} {C : Ctx D X} {P Q : X → Prop} {r : Nat} : E C r P → E C r Q → E C r (fun x => P x ∨ Q x)
  | neg {X : Type} {C : Ctx D X} {P : X → Prop} {r : Nat} : E C r P → E C (r+1) (fun x => ¬ P x)
  | ex {X V : Type} [Few V] {C : Ctx D X} {f : X → D} {r : Nat} {P : Ext X V D → Prop} :
     T C f → E (bind C V) (r+1) P →
     E C (r+1) (fun x => ∃ v, Box (f x) v ∧ P (x,v))

def U (C : Ctx D X) (r : Nat) (P : X → Prop) := E C r (fun x => ¬ P x)
def Both (C : Ctx D X) (r : Nat) (P : X → Prop) := E C r P ∧ U C r P

theorem E.iff (a : E C r P) (h : ∀ x, P x ↔ Q x) : E C r Q := by
  rwa [← funext (fun x => propext (h x))]
theorem E.up (a : E C r P) : E C (r+1) P := by
  induction a with
  | le h k => exact .le h k
  | nle h k => exact .nle h k
  | and _ _ p q => exact p.and q
  | or _ _ p q => exact p.or q
  | neg _ p => exact p.neg
  | ex h _ p => exact .ex h p
theorem E.lift (a : E C r P) (h : r ≤ s) : E C s P := by
  induction h with
  | refl => exact a
  | step _ ih => exact ih.up
theorem E.sub {u : Y → X} (a : E C r P) (b : Sub C B u) : E B r (fun y => P (u y)) := by
  induction a generalizing Y with
  | le h k => exact .le (h.sub b) (k.sub b)
  | nle h k => exact .nle (h.sub b) (k.sub b)
  | and _ _ p q => exact (p b).and (q b)
  | or _ _ p q => exact (p b).or (q b)
  | neg _ p => exact (p b).neg
  | @ex X V _ C f r P h _ ih =>
    exact .ex (P:=fun z => P (u z.1,z.2)) (h.sub b)
      (ih (u:=fun z : Ext Y V D => (u z.1,z.2)) (B:=bind B V)
        ((b.comp proj).pair (fun i => slot i)))
theorem E.wk (a : E C r P) : E (bind C V) r (fun z => P z.1) := a.sub proj
theorem E.eq (a : T C f) (b : T C g) : E C r (fun x => f x = g x) :=
  ((E.le a b).and (.le b a)).iff (fun _ =>
    ⟨fun h => anti h.1 h.2, fun e => by rw [e]; exact ⟨refl _,refl _⟩⟩)
theorem E.top : E C r (fun _ => True) := (E.le T.zero T.zero).iff fun _ => iff_true_intro (refl _)
theorem E.false : E C r (fun _ => False) :=
  (E.nle T.zero T.zero).iff fun _ => iff_false_intro (fun h => h (refl _))
theorem E.const (p : Prop) : E C r (fun _ => p) := by
  by_cases h : p
  · exact E.top.iff fun _ => (iff_true_intro h).symm
  · exact E.false.iff fun _ => (iff_false_intro h).symm
theorem E.all [Few V] {p : V → X → Prop} (h : ∀ i, E C r (p i)) :
    E C r (fun x => ∀ i, p i x) := by
  obtain ⟨l,hl⟩ := Few.cover (V:=V)
  suffices a : E C r (fun x => ∀ i ∈ l, p i x) from
    a.iff fun x => ⟨fun b i => b i (hl i),fun b i _ => b i⟩
  clear hl
  induction l with
  | nil => simpa using (E.top (C:=C) (r:=r))
  | cons i l ih => simpa only [List.forall_mem_cons] using (h i).and ih
theorem E.some [Few V] {p : V → X → Prop} (h : ∀ i, E C r (p i)) :
    E C r (fun x => ∃ i, p i x) := by
  obtain ⟨l,hl⟩ := Few.cover (V:=V)
  suffices a : E C r (fun x => ∃ i ∈ l, p i x) from
    a.iff fun x => ⟨fun ⟨i,_,b⟩ => ⟨i,b⟩,fun ⟨i,b⟩ => ⟨i,hl i,b⟩⟩
  clear hl
  induction l with
  | nil => simpa using (E.false (C:=C) (r:=r))
  | cons i l ih =>
    apply ((h i).or ih).iff
    intro x
    constructor
    · rintro (a|⟨j,b,c⟩)
      · exact ⟨i,.head _,a⟩
      · exact ⟨j,.tail _ b,c⟩
    · rintro ⟨j,hj,b⟩
      rcases List.mem_cons.mp hj with rfl|a
      · exact .inl b
      · exact .inr ⟨j,a,b⟩
theorem E.box [Few V] {v : X → V → D} (a : T C f) (b : ∀ i, T C (fun x => v x i)) :
    E C r (fun x => Box (f x) (v x)) :=
  E.all (p:=fun i x => v x i ≤ f x) (fun i => .le (b i) a)

def Ind (P : D → Prop) := P 0 → (∀ x, P x → P (x+1)) → ∀ x, P x
def IE (D : Type) [Ar D] (r : Nat) := ∀ P, E (line D) r P → Ind P
def Delta (D : Type) [Ar D] := ∀ r, IE D r
def Adjacent (r : Nat) := ∀ (D : Type) [Ar D], IE D r → IE D (r+1)
end FiniteBasis.BA
