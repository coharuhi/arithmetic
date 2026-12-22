import FiniteBasis.Ultra
import FiniteBasis.Choice

/-! A restricted ultrapower. Its elements are classes of functions with
a bounded graph at the indicated level. We only take a power of one model. -/
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}

noncomputable section
structure System (D I : Type) [Ar D] (s : Nat) where
  ctx : Ctx D I
  u : Ultra I
  ind : IE D (s+1)
namespace System
variable {I : Type} (L : System D I s)
def Good := Small L.ctx (s+1)
def cl (f : I → D) := fun g : I → D => L.u.big (fun i => f i = g i)
structure K where
  val : (I → D) → Prop
  property : ∃ f, L.Good f ∧ val = L.cl f
variable {L}
def obj {f : I → D} (h : L.Good f) : L.K := ⟨L.cl f,f,h,rfl⟩
def rep (x : L.K) := x.property.choose
theorem repGood (x : L.K) : L.Good (rep x) := x.property.choose_spec.1
def Ev (x : L.K) (f : I → D) := L.u.big (fun i => rep x i = f i)
theorem self (x : L.K) : Ev x (rep x) := L.u.every fun _ => rfl
theorem ofMk {f : I → D} (h : L.Good f) : Ev (obj h) f := by
  have e : L.cl f = L.cl (rep (obj h)) := (obj h).property.choose_spec.2
  change L.cl (rep (obj h)) f
  rw [← e]
  exact L.u.every fun _ => rfl

variable {a b c d : L.K} {v w : I → D}
theorem Ev.eqv (h : Ev a v) (k : Ev b w) : a = b ↔ L.u.big (fun i => v i = w i) := by
  constructor
  · intro e; subst b
    exact L.u.mono (L.u.meet h k) fun _ p => p.1.symm.trans p.2
  · intro z
    have e : a.val = b.val := by
      rw [a.property.choose_spec.2,b.property.choose_spec.2]
      funext t
      exact propext (L.u.congr (L.u.mono (L.u.meet (L.u.meet h k) z)
        fun i p => by change rep a i = t i ↔ rep b i = t i; rw [p.1.1,p.1.2,p.2]))
    cases a; cases b; cases e; rfl

instance : Add L.K := ⟨fun x y => obj (L:=L) (Small.add (repGood x) (repGood y))⟩
instance : Mul L.K := ⟨fun x y => obj (L:=L) (Small.mul (repGood x) (repGood y))⟩
instance : LE L.K := ⟨fun x y => L.u.big (fun i => rep x i ≤ rep y i)⟩
def nat (L : System D I s) (n : Nat) : L.K := obj (L:=L) (T.numeral n).small
instance (n : Nat) : OfNat L.K n := ⟨nat L n⟩
instance : NatCast L.K := ⟨nat L⟩
instance : SMul Nat L.K := ⟨fun n a => nat L n * a⟩
instance : HPow L.K Nat L.K := ⟨fun x n => Nat.rec 1 (fun _ z => z * x) n⟩

theorem Ev.le (h : Ev a v) (k : Ev b w) : a ≤ b ↔ L.u.big (fun i => v i ≤ w i) :=
  L.u.congr (L.u.mono (L.u.meet h k) fun _ p => by rw [p.1,p.2])
theorem Ev.add (h : Ev a v) (k : Ev b w) : Ev (a+b) (fun i => v i + w i) := by
  have p := ofMk (L:=L) (Small.add (repGood a) (repGood b))
  exact L.u.mono (L.u.meet p (L.u.meet h k)) fun i z =>
    z.1.trans (congrArg₂ (· + ·) z.2.1 z.2.2)
theorem Ev.mul (h : Ev a v) (k : Ev b w) : Ev (a*b) (fun i => v i * w i) := by
  have p := ofMk (L:=L) (Small.mul (repGood a) (repGood b))
  exact L.u.mono (L.u.meet p (L.u.meet h k)) fun i z =>
    z.1.trans (congrArg₂ (· * ·) z.2.1 z.2.2)
theorem evN (n : Nat) : Ev (nat L n) (fun _ => num D n) := ofMk (L:=L) (T.numeral n).small
theorem ev0 : Ev (0 : L.K) (fun _ => 0) := by
  have t := evN (L:=L) 0
  rw [num0] at t
  exact t
theorem ev1 : Ev (1 : L.K) (fun _ => 1) := by
  have t := evN (L:=L) 1
  rw [numS,num0,Semiring.add_comm (0 : D),Semiring.add_zero] at t
  exact t

instance : Ar L.K where
  add_zero a := (((self a).add ev0).eqv (self a)).mpr (L.u.every fun _ => Semiring.add_zero _)
  add_comm a b := (((self a).add (self b)).eqv ((self b).add (self a))).mpr
    (L.u.every fun _ => Semiring.add_comm _ _)
  add_assoc a b c := ((((self a).add (self b)).add (self c)).eqv
    ((self a).add ((self b).add (self c)))).mpr (L.u.every fun _ => Semiring.add_assoc _ _ _)
  mul_assoc a b c := ((((self a).mul (self b)).mul (self c)).eqv
    ((self a).mul ((self b).mul (self c)))).mpr (L.u.every fun _ => Semiring.mul_assoc _ _ _)
  mul_comm a b := (((self a).mul (self b)).eqv ((self b).mul (self a))).mpr
    (L.u.every fun _ => CommSemiring.mul_comm _ _)
  one_mul a := ((ev1.mul (self a)).eqv (self a)).mpr (L.u.every fun _ => Semiring.one_mul _)
  mul_zero a := (((self a).mul ev0).eqv ev0).mpr (L.u.every fun _ => Semiring.mul_zero _)
  right_distrib a b c := ((((self a).add (self b)).mul (self c)).eqv
    (((self a).mul (self c)).add ((self b).mul (self c)))).mpr
      (L.u.every fun _ => Semiring.right_distrib _ _ _)
  mul_one a := (((self a).mul ev1).eqv (self a)).mpr (L.u.every fun _ => Semiring.mul_one _)
  zero_mul a := ((ev0.mul (self a)).eqv ev0).mpr (L.u.every fun _ => Semiring.zero_mul _)
  left_distrib a b c := (((self a).mul ((self b).add (self c))).eqv
    (((self a).mul (self b)).add ((self a).mul (self c)))).mpr
      (L.u.every fun _ => Semiring.left_distrib _ _ _)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := ((evN (n+1)).eqv ((evN n).add ev1)).mpr (L.u.every fun _ => numS _)
  refl a := L.u.every fun _ => refl _
  trans h k := L.u.mono (L.u.meet h k) fun _ z => trans z.1 z.2
  anti {a b} h k := ((self a).eqv (self b)).mpr (L.u.mono (L.u.meet h k) fun _ z => anti z.1 z.2)
  dich a b := by
    rw [((self b).add ev1).le (self a)]
    exact L.u.either.mp (L.u.every fun _ => dich _ _)
  strict a h := L.u.impossible (L.u.mono ((((self a).add ev1).le (self a)).mp h)
    fun _ e => strict _ e)
  bot a := (ev0.le (self a)).mpr (L.u.every fun _ => bot _)
  addMono {a b c d} h k := (((self a).add (self c)).le ((self b).add (self d))).mpr
    (L.u.mono (L.u.meet h k) fun _ z => addMono z.1 z.2)
  mulMono {a b c d} h k := (((self a).mul (self c)).le ((self b).mul (self d))).mpr
    (L.u.mono (L.u.meet h k) fun _ z => mulMono z.1 z.2)
  diff {a b} h := by
    let A := bind (bind L.ctx Unit) Unit
    let R := fun z : Ext (Ext I Unit D) Unit D => fun t => z.2 () = z.1.2 () + t
    have e : E (bind A Unit) (s+1) (unary R) :=
      E.eq (slot ()).wk ((slot ()).wk.wk.add (slot ()))
    obtain ⟨g,hg,k⟩ := L.ind.pick (slot ()) e
    let m := fun i => ((i,fun _ : Unit => rep a i),fun _ : Unit => rep b i)
    have sm : MapS A L.ctx (s+1) m :=
      (sid.sm.pair fun _ => repGood a).pair fun _ => repGood b
    have w := ofMk (L:=L) (hg.map sm)
    refine ⟨_,((self b).eqv ((self a).add w)).mpr (L.u.mono h ?_)⟩
    intro i hi
    obtain ⟨z,hz⟩ := diff (show rep a i ≤ rep b i from hi)
    exact ((k (m i)).spec ⟨z,show z ≤ rep b i by rw [hz]; exact addR _ _,hz⟩).1

theorem evNum (n : Nat) : Ev (num L.K n) (fun _ => num D n) := evN n
end System
end
end FiniteBasis.BA
