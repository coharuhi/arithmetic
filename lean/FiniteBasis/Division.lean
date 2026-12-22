import FiniteBasis.Choice
import FiniteBasis.Selectors
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}

noncomputable section
theorem posAdd (a : D) : 1 ≤ 1+a := addL _ _
theorem grow {q : D} (h : 1 ≤ q) (t : D) : t ≤ q*t := by
  simpa only [Semiring.one_mul] using mulMono h (refl t)
theorem cancelLe {a b c : D} (h : a+c ≤ b+c) : a ≤ b := by
  rcases dich a b with l|l
  · exact l
  have k := trans (addMono l (refl c)) h
  have eq : b+1+c = b+c+1 := by grind
  exact False.elim (strict _ (eq ▸ k : b+c+1 ≤ b+c))

theorem remUnique {q a b u v : D} (ha : ¬ q ≤ u) (hb : ¬ q ≤ v)
    (e : u + q*a = v + q*b) : u = v := by
  have aux : ∀ (x y m n : D), ¬ q ≤ x → x + q*m = y + q*n → n ≤ m := by
    intro x y m n hx eq
    rcases dich n m with k|k
    · exact k
    have l := trans (mulMono (refl q) k) (addR y _)
    rw [← eq,Semiring.left_distrib,Semiring.mul_one,Semiring.add_comm (q*m)] at l
    exact False.elim (hx (cancelLe l))
  have eq := anti (aux v u b a hb e.symm) (aux u v a b ha e)
  subst b
  have l : ∀ a b : D, a=b → a ≤ b := by rintro x _ rfl; exact refl _
  exact anti (cancelLe (l _ _ e)) (cancelLe (l _ _ e.symm))

theorem divide (h : IE D (s+1)) (c q : D) (pos : 1 ≤ q) :
    ∃ t v, t ≤ c ∧ v ≤ c ∧ ¬ q ≤ v ∧ c = v + q*t := by
  have a : E (line D) (s+1) (fun t => q*t ≤ c) := E.le ((lit q).mul lineId) (lit c)
  obtain ⟨t,ht,m,k⟩ := h.max a c
    ⟨0,bot _,by simp only [Semiring.mul_zero]; exact bot _⟩
  obtain ⟨v,e⟩ := diff m
  rw [Semiring.add_comm] at e
  refine ⟨t,v,ht,?_,?_,e⟩
  · rw [e]; exact addL _ _
  · intro l
    have g : q*(t+1) ≤ c := by
      rw [e,Semiring.left_distrib,Semiring.mul_one,Semiring.add_comm (q*t)]
      exact addMono l (refl _)
    exact strict t (k _ (trans (grow pos _) g) g)

def residue (h : IE D (s+1)) (c a : D) :=
  (divide h c (1+a) (posAdd a)).choose_spec.choose
theorem residue_eq (h : IE D (s+1)) {c a v : D} :
    residue h c a = v ↔ ¬ 1+a ≤ v ∧ ∃ t, t ≤ c ∧ c = v+(1+a)*t := by
  let t := (divide h c (1+a) (posAdd a)).choose
  have p := (divide h c (1+a) (posAdd a)).choose_spec.choose_spec
  constructor
  · rintro rfl; exact ⟨p.2.2.1,t,p.1,p.2.2.2⟩
  · rintro ⟨hv,_,_,e⟩
    exact remUnique p.2.2.1 hv (p.2.2.2.symm.trans e)
theorem residue_cong (h : IE D (s+1)) {c a v : D} (small : ¬ 1+a ≤ v)
    (e : Selectors.Cong (1+a) c v) : residue h c a = v := by
  obtain ⟨p,q,z⟩ := e
  obtain ⟨u,t,_,m⟩ := (residue_eq h (c:=c) (a:=a)).mp rfl
  apply remUnique (a:=t+p) (b:=q) u small
  rw [Semiring.left_distrib,← Semiring.add_assoc,← m,z]

theorem E.res (h : IE D (s+1)) {t : X → D} (c : T C f) (a : T C g) (v : T C t) :
    E C (r+1) (fun x => residue h (f x) (g x) = t x) := by
  let R := fun x z => f x = t x+(1+g x)*z
  have k : E (bind C Unit) (r+1) (unary R) :=
    E.eq c.wk (v.wk.add ((T.one.add a.wk).mul (slot ())))
  exact ((E.nle (T.one.add a) v).and (E.one c k)).iff fun _ => (residue_eq h).symm

theorem T.res (h : IE D (s+1)) (c : T C f) (a : T C g) :
    Small C r (fun x => residue h (f x) (g x)) := by
  exact ⟨⟨_,c,fun x => (divide h (f x) (1+g x) (posAdd _)).choose_spec.choose_spec.2.1⟩,
    (E.res h c.wk a.wk (slot ())).iff fun _ => eq_comm⟩
theorem Small.res (h : IE D (s+1)) (c : Small C r f) (a : Small C r g) :
    Small C r (fun x => residue h (f x) (g x)) := by
  have m : MapS (bind (bind C Unit) Unit) C r (fun x => ((x,fun _ => f x),fun _ => g x)) :=
    (sid.sm.pair fun _ => c).pair fun _ => a
  exact (T.res h (slot ()).wk (slot ())).map m
theorem E.read [Few V] (h : IE D (s+1)) {v : X → V → D}
    (hv : ∀ i, T C (fun x => v x i)) (a : T C f)
    {F : Ext X V D → Prop} (e : E (bind C V) (r+1) F) :
    E C (r+1) (fun x => F (x,fun i => residue h (v x i) (f x))) :=
  inline (w:=fun x i => residue h (v x i) (f x)) (fun i => T.res h (hv i) a) e
end
end FiniteBasis.BA
