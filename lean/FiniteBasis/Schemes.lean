import FiniteBasis.Wilkie
/-! Equivalence of the two presentations of the induction schemes and
of the descriptions of the standard-model hierarchy. -/
namespace FiniteBasis.BA.FO
open Ar
variable {D : Type} [Ar D] {X V W : Type} {C : Ctx D X} {r s : Nat}


/-- The scheme for existential-first alternating prenex formulas.
All parameters are universally quantified. -/
def PrenexInduction (D : Type) [Ar D] (r : Nat) :=
  ∀ (n : Nat) (φ : Form (Sum (Fin n) Unit)), Prenex r φ → ∀ v : Fin n → D, Ind (sectionAt φ v)

/-- Even if the semantic context names every element, each single
induction instance can be expressed using a finite tuple of parameters. -/
theorem finiteParameters {H : D → Prop} (e : E (line D) r H) :
    ∃ (n : Nat) (φ : Form (Sum (Fin n) Unit)) (v : Fin n → D),
      Prenex r φ ∧ H = sectionAt φ v := by
  let A : Ctx D D := fun f => f = id
  let c : Ctx D Unit := fun _ => True
  have fac : Factors (line D) A c (fun _ => ()) id := by
    rintro _ (rfl|⟨d,rfl⟩)
    · exact (T.var (C:=A) (f:=id) rfl).ft
    · exact paramFT (t:=fun _ => d) trivial
  obtain ⟨W,_,w,Q,_,g,eq⟩ := e.factor fac
  obtain ⟨l,hl⟩ := Few.cover (V:=W)
  obtain ⟨ι,hι⟩ := Classical.axiomOfChoice (fun i => List.get_of_mem (hl i))
  let v := fun j => w () (l.get j)
  let env := fun z : Ext D (Fin l.length) D => Sum.elim z.2 (fun _ : Unit => z.1)
  have names : Names (bind A (Fin l.length)) env := by
    rintro _ (⟨t,a,rfl⟩|⟨j,rfl⟩)
    · change t = id at a
      subst t
      exact ⟨.inr (),rfl⟩
    · exact ⟨.inl j,rfl⟩
  let small := fun z : Ext D (Fin l.length) D => (z.1,fun i => z.2 (ι i))
  have sub : Sub (bind A W) (bind A (Fin l.length)) small :=
    proj.pair fun i => slot (ι i)
  obtain ⟨φ,k,b⟩ := prenex (g.sub sub) names
  refine ⟨_,φ,v,k,?_⟩
  funext x
  have u : H x = Q (x,w ()) := congrFun eq x
  rw [u]
  exact propext (by simpa only [small,env,v,hι,sectionAt] using b (x,v))

theorem prenexInductionIff : PrenexInduction D r ↔ Fragment D r := by
  constructor
  · intro j
    apply fragmentIff.mpr
    intro P h
    obtain ⟨n,φ,v,k,eq⟩ := finiteParameters h
    rw [eq]
    exact j n φ k v
  · exact fun j n φ g => j _ φ g.grade

/-- Relations of arity n on standard natural numbers, without parameters. -/
abbrev Relation (n : Nat) := (Fin n → Nat) → Prop

def DeltaZero (n : Nat) (P : Relation n) :=
  ∃ φ : Form (Fin n), φ.bounded ∧ ∀ x, P x ↔ φ.sat x

def Level (d n : Nat) (P : Relation n) :=
  ∃ ψ : Form (Fin n), Prenex d ψ ∧ ∀ x, P x ↔ ψ.sat x

theorem classesIff : DescriptiveCollapse ↔ ∃ d : Nat, ∀ n : Nat, DeltaZero n = Level d n := by
  constructor
  · rintro ⟨d,k⟩
    refine ⟨d,fun n => funext fun P => propext ⟨?_,?_⟩⟩
    · rintro ⟨φ,b,e⟩
      obtain ⟨ψ,p,f⟩ := k n φ b
      exact ⟨ψ,p,fun x => (e x).trans (f x)⟩
    · rintro ⟨ψ,b,e⟩
      exact ⟨ψ,b.grade.1,e⟩
  · rintro ⟨d,h⟩
    refine ⟨d,?_⟩
    intro n φ b
    change Level d n (fun x => φ.sat x)
    rw [← h]
    exact ⟨φ,b,fun _ => Iff.rfl⟩

theorem natBounded : BoundedInduction Nat := boundedIff.mpr standardModel
end FiniteBasis.BA.FO
