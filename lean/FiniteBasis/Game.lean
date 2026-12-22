import FiniteBasis.Cut
import FiniteBasis.Advice
namespace FiniteBasis.BA
open Ar Lean.Grind Tables FiniteBasis.BA.System
noncomputable section
variable {D V W : Type} [Ar D] {s : Nat} {h : IE D (s+1)}
  {R : Ext (V → D) W D → Prop}
variable {m : Nat}

structure Play (D V W : Type) (m : Nat) where
  b : D
  x : Fin m → V → D
  w : Fin m → W → D
namespace Play
inductive cols : Ctx D (Play D V W m)
  | size : cols b
  | ask (j i) : cols (fun p => p.x j i)
  | reply (j i) : cols (fun p => p.w j i)
def legal (R : Ext (V → D) W D → Prop) (p : Play D V W m) :=
  ∀ j, Box p.b (p.x j) ∧ Box p.b (p.w j) ∧ R (p.x j,p.w j)
abbrev Hits (D V W : Type) (m : Nat) := Fin m → Play D V W m → Prop
def wins (R : Ext (V → D) W D → Prop) (G : Hits D V W m) :=
  ∀ p, legal R p → ∃ j, G j p
structure Rules (s : Nat) (R : Ext (V → D) W D → Prop) (G : Hits D V W m) : Prop where
  test : ∀ j, Both cols (s+2) (G j)
  sound : ∀ j p, G j p → ∃ w, Box p.b w ∧ R (p.x j,w)
  past : ∀ j p q, p.b = q.b → p.x = q.x → (∀ i, i < j → p.w i = q.w i) →
    (G j p ↔ G j q)

def empty : Hits D V W m := fun _ _ => False
theorem emptyRules : Rules s R (empty (m:=m)) :=
  ⟨fun _ => ⟨E.false,(E.const False).openU⟩,fun _ _ h => False.elim h,fun _ _ _ _ _ _ => Iff.rfl⟩
theorem Rules.union {G H : Hits D V W m} (a : Rules s R G) (b : Rules s R H) :
    Rules s R (fun j p => G j p ∨ H j p) where
  test j := ⟨(a.test j).1.or (b.test j).1,(a.test j).2.or (b.test j).2⟩
  sound j p k := k.elim (a.sound j p) (b.sound j p)
  past j p q e f d := or_congr (a.past j p q e f d) (b.past j p q e f d)

structure Roof (D V W : Type) [Ar D] (m : Nat) where
  val : D → D
  term : T (plain D Unit) (fun x => val (x ()))
  high : ∀ b k, k ≤ m → cap m k b ≤ val b

theorem roofExists (D V W : Type) [Ar D] (m : Nat) : Nonempty (Roof D V W m) := by
  obtain ⟨t,a,k⟩ := roof m (C:=plain D Unit) (f:=fun x => x ()) (.var ⟨(),rfl⟩)
  have e : Sub (plain D Unit) (plain D Unit) (fun x _ => x ()) := by
    rintro _ ⟨i,rfl⟩; exact .var ⟨(),rfl⟩
  exact ⟨fun b => t (fun _ => b),a.sub e,fun b => k (fun _ => b)⟩

def make (z : Roof D V W m) (p : Play D V W m) : State D V W :=
  ⟨p.b,num D m,scale m p.b,quot m p.b,z.val p.b,
    fun i => Selectors.code (scale m p.b) (quot m p.b) (fun j => p.x j i),
    fun l => if e : l < m then p.w ⟨l,e⟩ else fun _ => 0⟩
variable (z : Roof D V W m)
theorem makeAsk (h : IE D (s+1)) (p : Play D V W m) (hx : ∀ i, Box p.b (p.x i)) (j : Fin m) :
    State.ask h (make z p) j.val = p.x j := by
  funext i
  exact correct h (size m p.b) (divs (Nat.le_refl m) p.b)
    (v:=fun j => p.x j i) (fun j => hx j i) j
theorem makeReady (h : IE D (s+1)) {p : Play D V W m} (a : legal R p) {j : Nat} (l : j < m) :
    State.ready h R j (make z p) := by
  refine ⟨?_,size m p.b,divs (Nat.le_of_lt l) _,z.high p.b j (by omega),?_⟩
  · change num D j + 1 ≤ num D m
    rw [← numS]; exact numLe l
  · unfold State.yes
    rw [makeAsk z h p (fun i => (a i).1) ⟨j,l⟩]
    simpa only [make,dite_eq_left l] using (a ⟨j,l⟩).2
theorem makeSub (j : Nat) : Sub (State.stage j) cols (make z) := by
  rintro t (a|⟨l,_,i,rfl⟩)
  · have hb : T (cols (D:=D) (V:=V) (W:=W) (m:=m)) b := T.var .size
    cases a with
    | box => exact hb
    | length => exact T.numeral _
    | scale => exact (T.numeral _).mul hb
    | quo => exact (T.numeral _).mul hb
    | height =>
      have u : Sub (plain D Unit) cols (fun p : Play D V W m => fun _ => p.b) := by
        rintro _ ⟨_,rfl⟩; exact hb
      exact z.term.sub u
    | table i =>
      exact termCode (C:=cols (V:=V) (W:=W) (m:=m)) (f:=fun p => scale m p.b) (v:=fun p j => p.x j i) (e:=fun p => quot m p.b)
        ((T.numeral _).mul hb) (fun _ => (T.numeral _).mul hb)
        (fun j => T.var (.ask j i))
  · by_cases e : l < m
    · simp only [make,dite_eq_left e]; exact T.var (.reply _ _)
    · simp only [make,dite_eq_right e]; exact T.zero

theorem makeSame {p q : Play D V W m} {j : Fin m} (e : p.b = q.b)
    (a : p.x = q.x) (f : ∀ i, i < j → p.w i = q.w i) :
    Same (State.stage j.val) (make z p) (make z q) := by
  rintro t (b|⟨l,k,i,rfl⟩)
  · cases b <;> simp only [make,e,a]
  · have lt : l < m := by omega
    simp only [make,dite_eq_left lt,f ⟨l,lt⟩ k]
def single (j : Fin m) (v : State D V W → W → D) (R : Ext (V → D) W D → Prop) :
    Hits D V W m := fun i p => i = j ∧ Box p.b (v (make z p)) ∧ R (p.x j,v (make z p))
theorem singleRules [Few W] (hr : U (bind (plain D V) W) (s+1) R)
    {j : Fin m} {v : State D V W → W → D}
    (hv : ∀ i, Small (State.stage j.val) (s+1) (fun a => v a i)) :
    Rules s R (single z j v R) where
  test i := by
    let C := cols (D:=D) (V:=V) (W:=W) (m:=m)
    have sv := fun k => (hv k).sub (makeSub z j.val)
    have sx : Sub (plain D V) C (fun p => p.x j) := by
      rintro _ ⟨k,rfl⟩; exact T.var (.ask _ _)
    have m1 := sx.sm.pair (v:=fun p => v (make z p)) sv
    have m2 := (sid (C:=C)).sm.pair (v:=fun p => v (make z p)) sv
    have bb : E (bind C W) 0 (fun a => Box a.1.b a.2) :=
      E.box (v:=Prod.snd) (T.var cols.size).wk (fun k => slot k)
    have t := ((bb.lift (Nat.zero_le _)).map m2).and (hr.next.map m1)
    have u : U C (s+2) (fun p => Box p.b (v (make z p)) ∧ R (p.x j,v (make z p))) :=
      U.and (P:=fun p => Box p.b (v (make z p))) (Q:=fun p => R (p.x j,v (make z p)))
        (E.map (C:=bind C W) (r:=s+1) (P:=fun a => ¬ Box a.1.b a.2) (bb.openU (r:=s+2)) m2)
        (E.map (P:=fun y => ¬ R y) (E.up (P:=fun y => ¬ R y) hr) m1)
    exact ⟨(E.const (i=j)).and t, (E.const (i=j)).openU.and u⟩
  sound := by rintro i p ⟨rfl,k⟩; exact ⟨_,k⟩
  past := by
    intro i p q e a f
    by_cases ij : i = j
    · subst i
      have l := funext fun k => (hv k).same (makeSame z e a f)
      change v (make z p) = v (make z q) at l
      simp only [single,e,a,l]
    · simp [single,ij]
end Play
end
end FiniteBasis.BA
