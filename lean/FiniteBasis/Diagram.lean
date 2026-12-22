import FiniteBasis.Support
import FiniteBasis.Induction
import FiniteBasis.Tables
/-! An infinite adverse diagram for a fixed universal relation.
The free quotient columns describe a single scale for all standard lengths. -/
namespace FiniteBasis.BA
open Ar Lean.Grind Tables FiniteBasis.BA.System
noncomputable section
variable {D V W : Type} [Ar D] {s : Nat} {h : IE D (s+1)}
  {R : Ext (V → D) W D → Prop}


structure State (D V W : Type) where
  b : D
  n : D
  d : D
  e : Nat → D
  H : D
  X : V → D
  w : Nat → W → D

namespace State
abbrev I (D V W : Type) := State D V W
inductive Public : Ctx D (I D V W)
  | box : Public b
  | length : Public n
  | scale : Public d
  | quo (i) : Public (fun a => a.e i)
  | height : Public H
  | table (i) : Public (fun a => a.X i)
def stage (j : Nat) : Ctx D (I D V W) :=
  fun t => Public t ∨ ∃ l, l < j ∧ ∃ i, t = fun a => a.w l i
def full : Ctx D (I D V W) :=
  fun t => Public t ∨ ∃ l i, t = fun a => a.w l i
omit [Ar D] in
theorem exhaust : Exhaust (full (D:=D) (V:=V) (W:=W)) stage := by
  rintro t (a|⟨j,i,e⟩)
  · exact ⟨0,fun _ _ => .inl a⟩
  · exact ⟨j+1,fun k h => .inr ⟨j,h,i,e⟩⟩
def ask (h : IE D (s+1)) (a : I D V W) (j : Nat) :=
  fun i => get h a.d (a.X i) (num D j)
def yes (h : IE D (s+1)) (R : Ext (V → D) W D → Prop) (j : Nat)
    (a : I D V W) (w : W → D) := Box a.b w ∧ R (ask h a j,w)

def ready (h : IE D (s+1)) (R : Ext (V → D) W D → Prop) (j : Nat)
    (a : I D V W) :=
  num D j + 1 ≤ a.n ∧ a.b ≤ a.d ∧ Selectors.Divisions j a.d a.e ∧
  Selectors.code a.d a.e (fun _ : Fin j => a.b) ≤ a.H ∧ yes h R j a (a.w j)

inductive Need (h : IE D (s+1)) (R : Ext (V → D) W D → Prop) : Test (I D V W) → Prop
  | row (j : Nat) : Need h R (ready h R j)
  | miss (j : Nat) (v : I D V W → W → D)
    (hv : ∀ i, Small (stage j) (s+1) (fun a => v a i)) :
    Need h R (fun a => ¬ yes h R j a (v a))

def valid (h : IE D (s+1)) (R : Ext (V → D) W D → Prop)
    (a : I D V W) (t : D) (v : W → D) :=
    ¬ ∃ j, j ≤ t ∧ ¬ t ≤ j ∧ ¬ (Box a.b (fun i => get h a.d (v i) j) ∧
        R (fun i => get h a.d (a.X i) j,fun i => get h a.d (v i) j))

abbrev Z (D V W : Type) := Ext (Ext (I D V W) Unit D) W D
def body (h : IE D (s+1)) (R : Ext (V → D) W D → Prop) (z : Z D V W) :=
  valid h R z.1.1 (z.1.2 ()) z.2
theorem check [Few W] (h : IE D (s+1))
    (hr : U (bind (plain D V) W) (s+1) R) :
    U (bind (bind (Small (full (D:=D) (V:=V) (W:=W)) (s+1)) Unit) W)
      (s+1) (body h R) := by
  let A := bind (bind (Small (full (D:=D) (V:=V) (W:=W)) (s+1)) Unit) W
  let C := bind A Unit
  have pub {t : I D V W → D} (p : Public t) :
      T C (fun z => t z.1.1.1) :=
    (T.var (C:=Small full (s+1)) (f:=t) (T.small (T.var (.inl p)))).wk.wk.wk
  let u := fun z : Ext (Z D V W) Unit D => (z.2 ()+1)*z.1.1.1.d
  have hu : T C u := ((slot ()).add T.one).mul (pub .scale)
  let x := fun z : Ext (Z D V W) Unit D => fun i => residue h (z.1.1.1.X i) (u z)
  let w := fun z : Ext (Z D V W) Unit D => fun i => residue h (z.1.2 i) (u z)
  have ix : MapS (plain D V) C s x := by
    rintro _ ⟨i,rfl⟩
    exact T.res h (pub (.table i)) hu
  have iw : ∀ i, Small C s (fun z => w z i) :=
    fun i => T.res h (slot i).wk hu
  have nR := E.map (P:=fun z => ¬ R z) hr (ix.pair (v:=w) iw)
  have nB : E C (s+1) (fun z => ¬ Box z.1.1.1.b (w z)) := by
    apply (E.some (p:=fun i z => ¬ w z i ≤ z.1.1.1.b)
      (fun i => (iw i).nle (pub .box).small)).iff
    intro z; simp [Box]
  have no := (nB.or nR).iff (Q:=fun z => ¬ (Box z.1.1.1.b (w z) ∧ R (x z,w z)))
    fun _ => by grind
  have bad := (E.nle (C:=C) (slot ()).wk.wk (slot ())).and no
  unfold U
  apply E.iff (E.one (C:=A) (slot ()).wk
    (R:=fun z j => ¬ z.1.2 () ≤ j ∧ ¬ (Box z.1.1.b (fun i => get h z.1.1.d (z.2 i) j) ∧
      R (fun i => get h z.1.1.d (z.1.1.X i) j,fun i => get h z.1.1.d (z.2 i) j))) bad)
  intro z; simp only [body,valid,not_not]

def raw (k : Nat) (a : I D V W) (i : W) :=
  Selectors.code a.d a.e (fun j : Fin k => a.w j.val i)
theorem rawTerm (k : Nat) (i : W) : T full (fun a : I D V W => raw k a i) :=
  termCode (v:=fun a (j : Fin k) => a.w j.val i) (e:=e)
    (.var (.inl .scale)) (fun l => .var (.inl (.quo l)))
    (fun j => .var (.inr ⟨j.val,i,rfl⟩))
theorem rawValid {k : Nat} {a : I D V W} (supply : ready h R k a)
    (rows : ∀ j : Fin k, ready h R j.val a) :
    Box a.H (raw k a) ∧ valid h R a (num D k) (raw k a) := by
  obtain ⟨_,bd,di,cap,_⟩ := supply
  have small (i : W) : Box a.b (fun j : Fin k => a.w j.val i) :=
    fun j => (rows j).2.2.2.2.1 i
  constructor
  · exact fun i => trans (codeMono a.d a.e (small i)) cap
  · rintro ⟨j,hj,nj,bad⟩
    obtain ⟨l,hl,rfl⟩ := initial hj
    have ne : l ≠ k := fun e => nj (e ▸ refl _)
    let t : Fin k := ⟨l,by omega⟩
    have eq : (fun i => get h a.d (raw k a i) (num D l)) = a.w l :=
      funext fun i => correct h bd di (small i) t
    rw [eq] at bad
    exact bad (rows t).2.2.2.2
end State
end
end FiniteBasis.BA
