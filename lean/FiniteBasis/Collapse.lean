import FiniteBasis.Translate
/-! Collapse inside the hierarchy of induction theories. -/
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}

theorem onInterval (adj : Adjacent (s+1)) (h : IE D (s+1)) {H : D → Prop}
    (e : E (line D) r H) (a : D) :
    ∃ G, E (line D) (s+2) G ∧ ∀ x, x ≤ a → (H x ↔ G x) := by
  let B : Ctx D Unit := fun _ => True
  have scope : Scope (line D) B (fun _ => ()) (fun x => x ≤ a) := by
    constructor
    · exact fun g _ => lit (g ())
    · rintro _ (rfl|⟨c,rfl⟩)
      · exact ⟨fun _ => a,.var trivial,fun _ ha => ha⟩
      · exact ⟨fun _ => c,.var trivial,fun _ _ => refl _⟩
  obtain ⟨V,_,_,_,F,_,_,f,u,k⟩ := translate adj h scope e
  obtain ⟨v,hv,m⟩ := u ()
  exact ⟨fun x => F (x,v),f.sub (sid.pair (v:=fun _ => v) (fun i => lit (v i))),
    fun x hx => k x v hx hv m⟩

/-- Adjacent entailment in the class of arithmetic structures forces
all bounded induction in every model of the lower fragment. -/
theorem adjacentCollapse (adj : Adjacent (s+1)) (h : IE D (s+1)) : Delta D := by
  intro r H e h0 step a
  obtain ⟨G,g,k⟩ := onInterval adj h e a
  let J := fun x => ¬ x ≤ a ∨ G x
  have j : E (line D) (s+2) J := (E.nle lineId (lit a)).or g
  have start : J 0 := .inr ((k _ (bot a)).mp h0)
  have next : ∀ x, J x → J (x+1) := by
    intro x hx
    by_cases b : x+1 ≤ a
    · have l := ltWeak b
      exact .inr ((k _ b).mp (step x ((k x l).mpr (hx.resolve_left fun z => z l))))
    · exact .inl b
  exact (k a (refl _)).mpr ((adj D h J j start next a).resolve_left fun z => z (refl a))

theorem adjacentIff (s : Nat) :
    Adjacent (s+1) ↔ (∀ (M : Type) [Ar M], IE M (s+1) ↔ Delta M) := by
  constructor
  · intro a M _
    exact ⟨adjacentCollapse a,fun h => h _⟩
  · intro k M _ h
    exact (k M).mp h _

theorem standardModel : Delta Nat := by
  intro r P _ z step n
  exact Nat.rec z step n

theorem standardLevel (adj : Adjacent (s+1)) (A : Ctx Nat X) (F : X → Prop)
    (h : ∃ n, E A n F) : E A (s+4) F := by
  obtain ⟨_,e⟩ := h
  exact globalLevel adj (standardModel _) e
end FiniteBasis.BA
