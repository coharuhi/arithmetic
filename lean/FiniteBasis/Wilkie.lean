import FiniteBasis.Los
/-! An arbitrary finite first-order basis forces a uniform bound on the
alternating prenex level of every bounded predicate of the standard model. -/
namespace FiniteBasis.BA.FO
open Ar
variable {D : Type} [Ar D] {X V W : Type} {C : Ctx D X} {r s : Nat}


abbrev Sentence := Form Empty
def models (D : Type) [Ar D] (Γ : List Sentence) :=
  ∀ φ ∈ Γ, φ.sat (fun e : Empty => (nomatch e : D))

def FiniteBasisExists :=
  ∃ Γ : List Sentence, ∀ (D : Type) [Ar D], models D Γ ↔ BoundedInduction D

theorem unboundedFilter : ∃ u : Ultra Nat, ∀ n, u.big (fun i => n ≤ i) := by
  let S := fun p : Test Nat => ∃ n, p = fun i => n ≤ i
  have a : FIP S := by
    intro l hl
    suffices h : ∃ n, ∀ i, n ≤ i → Holds l i by
      obtain ⟨n,k⟩ := h
      exact ⟨n,k n (Nat.le_refl _)⟩
    induction l with
    | nil => exact ⟨0,fun _ _ => by simp [Holds]⟩
    | cons p l ih =>
      obtain ⟨t,k⟩ := ih (fun q b => hl q (.tail _ b))
      obtain ⟨n,rfl⟩ := hl p (.head _)
      exact ⟨t+n,fun i e => List.forall_mem_cons.mpr
        ⟨show n ≤ i by omega,k i (by omega)⟩⟩
  obtain ⟨u,h⟩ := extend a
  exact ⟨u,fun n => h _ ⟨n,rfl⟩⟩

theorem eventuallyModels (L : Family Nat) (Γ : List Sentence) (h : models L.K Γ) :
    L.u.big (fun i => models (L.M i).D Γ) := by
  have t (φ : Sentence) (a : φ ∈ Γ) :
      L.u.big (fun i => φ.sat (fun e : Empty => (nomatch e : (L.M i).D))) :=
    (Family.los (L:=L) (x:=fun e : Empty => nomatch e)
      (y:=fun _ (e : Empty) => nomatch e) φ (fun e => nomatch e)).mp (h φ a)
  clear h
  induction Γ with
  | nil => exact L.u.every fun _ => by simp [models]
  | cons φ Γ ih =>
    have a := ih fun q k => t q (.tail _ k)
    exact L.u.mono (L.u.meet (t φ (.head _)) a) fun _ p => List.forall_mem_cons.mpr p

/-- Exactly r alternating blocks, in the notation
exists v₁, not (exists v₂, not (...)). The base is quantifier-free. -/
inductive Prenex : {V : Type} → Nat → Form V → Prop
  | matrix {V : Type} {φ : Form V} : φ.grade 0 → Prenex 0 φ
  | step {V : Type} {k n : Nat} (t : Term V) {φ : Form (Sum V (Fin k))} :
      Prenex n φ → Prenex (n+1) (.block t (.neg φ))

theorem Prenex.grade {φ : Form V} (h : Prenex r φ) : φ.grade r := by
  induction h with
  | matrix k => exact k
  | step _ _ k => exact ⟨k.1,Nat.max_le.mpr ⟨Nat.succ_pos _,Nat.succ_le_succ k.2⟩⟩

theorem prenex {P : X → Prop} {ρ : X → V → D} (h : E C r P) (n : Names C ρ) :
    ∃ φ : Form V, Prenex r φ ∧ ∀ x, P x ↔ φ.sat (ρ x) := by
  induction r generalizing X V with
  | zero =>
    obtain ⟨φ,k,e⟩ := reify h n
    exact ⟨φ,.matrix k,e⟩
  | succ r ih =>
    obtain ⟨W,_,f,R,t,d,k⟩ := h.pack
    obtain ⟨a,b⟩ := termReify t n
    obtain ⟨l,hl⟩ := Few.cover (V:=W)
    obtain ⟨ι,hι⟩ := Classical.axiomOfChoice (fun i => List.get_of_mem (hl i))
    let small := fun z : Ext X (Fin l.length) D => (z.1,fun i => z.2 (ι i))
    have m : Sub (bind C W) (bind C (Fin l.length)) small :=
      proj.pair fun i => slot (ι i)
    have e' : E (bind C (Fin l.length)) r (fun z => ¬ R (small z)) :=
      E.sub (P:=fun z => ¬ R z) d m
    obtain ⟨φ,u,e⟩ := ih e' (n.more _)
    refine ⟨_,.step a u,?_⟩
    intro x
    rw [k]
    have rule (v : Fin l.length → D) :
        R (x,fun i => v (ι i)) ↔ (Form.neg φ).sat (Sum.elim (ρ x) v) := by
      simpa only [Form.sat,push,small,Classical.not_not] using not_congr (e (x,v))
    constructor
    · rintro ⟨w,hw,g⟩
      refine ⟨fun j => w (l.get j),?_,(rule _).mp ?_⟩
      · intro j; rw [← b x]; exact hw _
      · simpa only [hι] using g
    · rintro ⟨v,hv,g⟩
      exact ⟨_,fun i => by rw [b x]; exact hv (ι i),(rule v).mpr g⟩

/-- The arithmetic characterization of hierarchy collapse. There is one
level for every arity and every formula. The equivalence is in ℕ. -/
def DescriptiveCollapse :=
  ∃ d : Nat, ∀ (n : Nat) (φ : Form (Fin n)), φ.bounded →
    ∃ ψ : Form (Fin n), Prenex d ψ ∧ ∀ x : Fin n → Nat, φ.sat x ↔ ψ.sat x

end FiniteBasis.BA.FO
