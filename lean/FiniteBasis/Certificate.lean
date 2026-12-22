import FiniteBasis.Extract
/-! Raw arrays for the fixed-suffix argument. The extra coordinate encodes
the least winning position. This presentation has fixed arity. -/
namespace FiniteBasis.BA
open Ar Lean.Grind Tables FiniteBasis.BA.System
noncomputable section
variable {D V W : Type} [Ar D] {s : Nat} {h : IE D (s+1)}
  {R : Ext (V → D) W D → Prop}
variable {m : Nat}
namespace Play
variable {G : Hits D V W m} {k : Fin m}

abbrev Tail (m : Nat) (V : Type) := Fin m × V
abbrev Tape (m : Nat) (V W : Type) := Sum (Tail m V) (Tail m W)
abbrev Advice (m : Nat) (V : Type) := Sum Unit (Tail m V)
def play (b : D) (v : Tape m V W → D) : Play D V W m :=
  ⟨b,fun j i => v (.inl (j,i)),fun j i => v (.inr (j,i))⟩
def arr {b : D} (x : Fin m → InBox b V) : Tail m V → D := fun p => (x p.1).val p.2
def tape {b : D} (x : Fin m → InBox b V) (w : Fin m → InBox b W) :
    Tape m V W → D := Sum.elim (arr x) (arr w)
def sameTail (k : Fin m) (t : Tail m V → D) (p : Play D V W m) :=
  ∀ j, k < j → ∀ i, p.x j i = t (j,i)
def miss (G : Hits D V W m) (k : Fin m) (p : Play D V W m) :=
  ∀ j, j ≤ k → ¬ G j p
def cov (R : Ext (V → D) W D → Prop) (G : Hits D V W m)
    (b : D) (k : Fin m) (t : Tail m V → D) :=
  ¬ ∃ v, Box b v ∧ sameTail k t (play b v) ∧
    (∀ j, j ≤ k → R ((play b v).x j,(play b v).w j)) ∧ miss G k (play b v)
def minimal (R : Ext (V → D) W D → Prop) (G : Hits D V W m)
    (b : D) (k : Fin m) (t : Tail m V → D) :=
  cov R G b k t ∧ ∀ j, j < k → ¬ ∃ v, Box b v ∧ cov R G b j v
def reject (R : Ext (V → D) W D → Prop) (G : Hits D V W m)
    (b : D) (k : Fin m) (t : Tail m V → D) (q : V → D) :=
  ∃ v, Box b v ∧ (∀ i, (play b v).x k i = q i) ∧ sameTail k t (play b v) ∧
    (∀ j, j < k → R ((play b v).x j,(play b v).w j)) ∧ miss G k (play b v)
def tag (a : Advice m V → D) := a (.inl ())
def tail (a : Advice m V → D) (p : Tail m V) := a (.inr p)
def admiss (R : Ext (V → D) W D → Prop) (G : Hits D V W m)
    (b : D) (a : Advice m V → D) :=
  Box b (tail a) ∧ ∃ k, tag a = num D k.val ∧ minimal R G b k (tail a)
def testNo (R : Ext (V → D) W D → Prop) (G : Hits D V W m)
    (b : D) (a : Advice m V → D) (q : V → D) :=
  ∃ k, tag a = num D k.val ∧ reject R G b k (tail a) q

variable {b : D}
theorem tapeBox (x : Fin m → InBox b V) (w : Fin m → InBox b W) :
    Box b (tape x w) := by
  rintro (⟨j,i⟩|⟨j,i⟩)
  · exact (x j).property i
  · exact (w j).property i
def decodeT {t : Tail m V → D} (ht : Box b t) (j : Fin m) : InBox b V :=
  ⟨fun i => t (j,i),fun i => ht (j,i)⟩
def dx {v : Tape m V W → D} (hv : Box b v) (j : Fin m) : InBox b V :=
  ⟨(play b v).x j,fun i => hv (.inl (j,i))⟩
def dw {v : Tape m V W → D} (hv : Box b v) (j : Fin m) : InBox b W :=
  ⟨(play b v).w j,fun i => hv (.inr (j,i))⟩

theorem covIff (a : Rules s R G) (t : Fin m → InBox b V) :
    cov R G b k (arr t) ↔ (offer a b).Covered k t := by
  classical
  constructor
  · intro h x w ht hk
    apply Classical.byContradiction
    intro no
    apply h
    exact ⟨_,tapeBox x w,fun j l i => congrArg (fun z : InBox b V => z.val i) (ht j l),
      hk,fun j l p => no ⟨j,l,p⟩⟩
  · rintro h ⟨v,hv,m,n,g⟩
    obtain ⟨j,l,p⟩ := h (dx hv) (dw hv) (fun j l => Subtype.ext (funext (m j l))) n
    exact g j l p

theorem minIff (a : Rules s R G) (t : Fin m → InBox b V) :
    minimal R G b k (arr t) ↔ (offer a b).Minimal k t := by
  refine and_congr (covIff a t) ⟨?_,?_⟩
  · intro h j hj v g
    exact h j hj ⟨arr v,fun i => (v i.1).property i.2,(covIff a v).mpr g⟩
  · rintro h j hj ⟨v,hv,g⟩
    exact h j hj (decodeT hv) ((covIff a (decodeT hv)).mp g)

theorem rejIff (a : Rules s R G) (t : Fin m → InBox b V) (q : InBox b V) :
    reject R G b k (arr t) q.val ↔ (offer a b).Reject k t q := by
  constructor
  · rintro ⟨v,hv,d,l,p,g⟩
    exact ⟨dx hv,dw hv,Subtype.ext (funext d),fun j hj => Subtype.ext (funext (l j hj)),p,g⟩
  · rintro ⟨x,w,d,l,p,g⟩
    exact ⟨_,tapeBox x w,fun i => congrArg (fun z : InBox b V => z.val i) d,
      fun j hj i => congrArg (fun z : InBox b V => z.val i) (l j hj),p,g⟩

theorem hasAdvice (a : Rules s R G) (hm : 0 < m) (hw : wins R G) (b : D) :
    ∃ t, Box (b+num D m) t ∧ admiss R G b t := by
  obtain ⟨j,w,h⟩ := (offer a b).hasMinimal hm (winOffer a hw b)
  refine ⟨Sum.elim (fun _ => num D j.val) (arr w),?_,
    (fun p => (w p.1).property p.2),j,rfl,(minIff a w).mpr h⟩
  rintro (_|p)
  · exact trans (numLe (Nat.le_of_lt j.isLt)) (addR _ _)
  · exact trans ((w p.1).property p.2) (addL _ _)

theorem numInject {n l : Nat} (e : num D n = num D l) : n = l := by
  have aux : ∀ i j, num D i = num D j → ¬ i < j := by
    intro i j k h
    have m := numLe (D:=D) (n:=i+1) (m:=j) h
    rw [numS,k] at m
    exact strict _ m
  have := aux _ _ e
  have := aux _ _ e.symm
  omega

theorem cert (a : Rules s R G) {t : Advice m V → D} {q : V → D}
    (ht : admiss R G b t) (hq : Box b q) :
    (¬ ∃ w, Box b w ∧ R (q,w)) ↔ testNo R G b t q := by
  obtain ⟨h,j,tagj,hm⟩ := ht
  let v := decodeT h
  let x : InBox b V := ⟨q,hq⟩
  have pre : (∃ w, Box b w ∧ R (q,w)) ↔ ∃ w, rel R b x w :=
    ⟨fun ⟨w,hw,k⟩ => ⟨⟨w,hw⟩,k⟩,fun ⟨w,k⟩ => ⟨w.val,w.property,k⟩⟩
  have eq := (offer a b).certificate ((minIff a v (k:=j)).mp hm) x
  rw [pre,eq,← rejIff]
  constructor
  · exact fun g => ⟨j,tagj,g⟩
  · rintro ⟨l,e,k⟩
    have id : j = l := Fin.ext (numInject (tagj.symm.trans e))
    subst l; exact k
end Play
end
end FiniteBasis.BA
