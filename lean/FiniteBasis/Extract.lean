import FiniteBasis.Game
namespace FiniteBasis.BA
open Ar Lean.Grind Tables FiniteBasis.BA.System
noncomputable section
variable {D V W : Type} [Ar D] {s : Nat} {h : IE D (s+1)}
  {R : Ext (V → D) W D → Prop}
variable {m : Nat}

namespace Play
variable [Few W]

theorem finite (hr : U (bind (plain D V) W) (s+1) R)
    (l : List (Test (State D V W))) (h : IE D (s+1))
    (hl : ∀ p ∈ l, State.Need h R p) :
    ∃ n : Nat, ∀ m, n ≤ m → ∀ z : Roof D V W m,
      ∃ G, Rules s R (m:=m) G ∧
        ∀ p, legal R p → (∀ j, ¬ G j p) → Holds l (make z p) := by
  induction l with
  | nil => exact ⟨0,fun _ _ _ => ⟨empty,emptyRules,by simp [Holds]⟩⟩
  | cons p l ih =>
    obtain ⟨n,k⟩ := ih (fun q b => hl q (.tail _ b))
    cases hl p (.head _) with
    | row j =>
      refine ⟨n+j+1,?_⟩
      intro m b z
      obtain ⟨G,hg,a⟩ := k m (by omega) z
      exact ⟨G,hg,fun p e f => List.forall_mem_cons.mpr
        ⟨makeReady z h e (by omega),a p e f⟩⟩
    | miss j v hv =>
      refine ⟨n+j+1,?_⟩
      intro m b z
      obtain ⟨G,hg,a⟩ := k m (by omega) z
      let i : Fin m := ⟨j,by omega⟩
      have u := singleRules z hr (j:=i) hv
      refine ⟨_,hg.union u,?_⟩
      intro p e f
      unfold Holds
      intro q hq
      rcases List.mem_cons.mp hq with rfl|bq
      case inr => exact a p e (fun j y => f j (.inl y)) q bq
      intro good
      unfold State.yes at good
      have eq : State.ask h (make z p) j = p.x i := makeAsk z h p (fun l => (e l).1) i
      rw [eq] at good
      exact f i (.inr ⟨rfl,good⟩)

theorem extract (adj : Adjacent (s+1)) (h : IE D (s+1))
    (hr : U (bind (plain D V) W) (s+1) R) :
    ∃ m, 0 < m ∧ ∃ G : Hits D V W m, Rules s R G ∧ wins R G := by
  classical
  apply Classical.byContradiction
  intro bad
  apply State.cut (h:=h) hr _ adj
  intro l hl
  obtain ⟨n,k⟩ := finite hr l h hl
  obtain ⟨z⟩ := roofExists D V W (n+1)
  obtain ⟨G,hg,a⟩ := k _ (by omega) z
  apply Classical.byContradiction
  intro nope
  apply bad
  refine ⟨n+1,by omega,G,hg,?_⟩
  intro p hp
  apply Classical.byContradiction
  intro g
  exact nope ⟨_,a p hp fun j y => g ⟨j,y⟩⟩

abbrev InBox (b : D) (V : Type) := {v : V → D // Box b v}
instance (b : D) : Nonempty (InBox b V) := ⟨fun _ => 0,fun _ => bot _⟩
def rel (R : Ext (V → D) W D → Prop) (b : D) (x : InBox b V) (w : InBox b W) :=
  R (x.val,w.val)
variable {G : Hits D V W m}
def offer (a : Rules s R G) (b : D) : Offers m (rel R b) where
  hit i x w := G i ⟨b,fun j => (x j).val,fun j => (w j).val⟩
  sound i x w h := by
    obtain ⟨v,hv,k⟩ := a.sound i _ h
    exact ⟨⟨v,hv⟩,k⟩
  past i x w v k := a.past i _ _ rfl rfl (fun j l => congrArg Subtype.val (k j l))
omit [Few W] in
theorem winOffer (a : Rules s R G) (k : wins R G) (b : D) : (offer a b).Wins := by
  intro x w h
  exact k ⟨b,fun j => (x j).val,fun j => (w j).val⟩
    fun j => ⟨(x j).property,(w j).property,h j⟩
end Play
end
end FiniteBasis.BA
