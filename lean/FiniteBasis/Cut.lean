import FiniteBasis.Diagram
/-! An actual induction failure in a model of IE_(s+1), assuming
finite satisfiability of the adverse diagram. -/
namespace FiniteBasis.BA
open Ar Lean.Grind Tables FiniteBasis.BA.System
noncomputable section
variable {D V W : Type} [Ar D] {s : Nat} {h : IE D (s+1)}
  {R : Ext (V → D) W D → Prop}

namespace State
variable [Few W]

theorem cut (hr : U (bind (plain D V) W) (s+1) R) (sat : FIP (Need h R)) :
    ¬ Adjacent (s+1) := by
  intro adj
  obtain ⟨u,hu⟩ := extend sat
  let L : System D (I D V W) s := ⟨full,u,h⟩
  have large (j : Nat) : u.big (ready h R j) := hu _ (.row j)
  have he : L.Good H := T.small (T.var (.inl .height))
  let bound := obj he
  have hh : Ev bound H := ofMk he
  obtain ⟨Q,hq,k⟩ := ((pointLink L).bindPair W).backE
    (Q:=fun z => ¬ body h R z) (check h hr) (Nat.le_refl _)
  let P := fun t => ∃ v, Box bound v ∧ ¬ Q (t,v)
  have ep : E (line L.K) (s+2) P := E.ex (lit bound) hq.neg
  have spec (t : L.K) (f : I D V W → D) (hf : L.Good f) (et : Ev t f) :
      P t ↔ ∃ w : I D V W → W → D, (∀ i, L.Good (fun a => w a i)) ∧
        u.big (fun a => Box a.H (w a) ∧ valid h R a (f a) (w a)) := by
    have link (v : W → L.K) (w : I D V W → W → D)
        (hw : ∀ i, L.Good (fun a => w a i)) (ew : ∀ i, Ev (v i) (fun a => w a i)) :
        ¬ Q (t,v) ↔ u.big (fun a => valid h R a (f a) (w a)) := by
      have g := k (t,v) (fun a => ((a,fun _ => f a),w a))
        ⟨⟨fun _ => rfl,hf,et⟩,fun i => ⟨hw i,ew i⟩⟩
      change Q (t,v) ↔ u.big (fun a => ¬ valid h R a (f a) (w a)) at g
      rw [g,u.flip]
      simp
    constructor
    · rintro ⟨v,hv,n⟩
      let w := fun a i => rep (v i) a
      have l := u.all (f:=fun i a => w a i ≤ a.H)
        (fun i => ((self (v i)).le hh).mp (hv i))
      exact ⟨w,fun i => repGood _,u.meet l ((link v w (fun _ => repGood _)
        (fun _ => self _)).mp n)⟩
    · rintro ⟨w,gw,g⟩
      let v := fun i => obj (gw i)
      exact ⟨v,fun i => ((ofMk (gw i)).le hh).mpr (u.mono g fun _ z => z.1 i),
        (link v w gw (fun _ => ofMk _)).mpr (u.mono g fun _ z => z.2)⟩
  have std (l : Nat) : P (num L.K l) := by
    apply (spec _ _ (T.numeral l).small (evNum l)).mpr
    have supply := u.all (f:=fun j : Fin l => ready h R j.val) fun j => large j.val
    exact ⟨raw l,fun i => (rawTerm l i).small,
      u.mono (u.meet (large l) supply) fun _ p => rawValid p.1 p.2⟩
  have only (t : L.K) (ht : P t) : ∃ j, t = num L.K j := by
    obtain ⟨w,gw,ok⟩ := (spec _ _ (repGood t) (self t)).mp ht
    obtain ⟨j,hj⟩ := eventAll (P:=fun i j => Small (stage j) (s+1) (fun a => w a i))
      (fun i => Small.support (gw i) exhaust)
    rcases dich t (num L.K j) with lo|hi
    · obtain ⟨z,_,e⟩ := initial lo
      exact ⟨z,e⟩
    have big := (((evNum (L:=L) j).add ev1).le (self t)).mp hi
    let v := fun a i => get h a.d (w a i) (num D j)
    have hv (i : W) : Small (stage j) (s+1) (fun a => v a i) :=
      Small.res h (hj j (Nat.le_refl j) i)
        (((T.numeral j).add T.one).mul (.var (.inl .scale))).small
    have fail := hu _ (.miss j v hv)
    apply False.elim
    apply u.impossible
    apply u.mono (u.meet (u.meet ok big) fail)
    intro a p
    exact p.1.1.2 ⟨num D j,ltWeak p.1.2,ltN p.1.2,p.2⟩
  have prog : ∀ t, P t → P (t+1) := by
    intro t ht
    obtain ⟨j,rfl⟩ := only _ ht
    rw [← numS]; exact std _
  have hn : L.Good n := T.small (T.var (.inl .length))
  have all := adj L.K (System.induction L) P ep (by simpa only [num0] using std 0) prog
  obtain ⟨j,e⟩ := only _ (all (obj hn))
  have ge : num L.K j + 1 ≤ obj hn :=
    (((evNum j).add ev1).le (ofMk hn)).mpr (u.mono (large j) fun _ p => p.1)
  rw [e] at ge
  exact strict _ ge
end State
end
end FiniteBasis.BA
