import FiniteBasis.Language
/-! Compactness for a family of requirements. The proof uses a tower
of families closed under extension and directed unions. -/
namespace FiniteBasis.BA
variable {I A : Type}
def Inc (a b : A → Prop) := ∀ p, a p → b p
theorem Inc.trans {a b c : A → Prop} (h : Inc a b) (k : Inc b c) :
    Inc a c := fun p hp => k p (h p hp)
def joinAll (F : (A → Prop) → Prop) : A → Prop := fun p => ∃ a, F a ∧ a p
def Chain (F : (A → Prop) → Prop) : Prop := ∀ a b, F a → F b → Inc a b ∨ Inc b a
inductive Tower (f : (A → Prop) → A → Prop) : (A → Prop) → Prop
  | step {a} : Tower f a → Tower f (f a)
  | sup {F} : Chain F → (∀ a, F a → Tower f a) → Tower f (joinAll F)
theorem fixed {f : (A → Prop) → A → Prop} (more : ∀ a, Inc a (f a)) :
    ∃ a, Tower f a ∧ f a = a := by
  classical
  let nice := fun a => ∀ b, Tower f b → Inc b a → ¬ Inc a b → Inc (f b) a
  have cmp (a) (ha : nice a) (b) (hb : Tower f b) : Inc b a ∨ Inc (f a) b := by
    induction hb with
    | @step b t ih =>
      rcases ih with k|k
      · by_cases m : Inc a b
        · have e : b = a := funext fun p => propext ⟨k p,m p⟩
          rw [e]; exact .inr fun _ h => h
        · exact .inl (ha _ t k m)
      · exact .inr (k.trans (more _))
    | @sup F _ _ ih =>
      by_cases h : ∀ c, F c → Inc c a
      · exact .inl fun p ⟨c,hc,m⟩ => h c hc p m
      · apply Or.inr
        apply Classical.byContradiction
        intro bad
        apply h
        exact fun c hc => (ih c hc).resolve_right fun r =>
          bad fun p m => ⟨c,hc,r p m⟩
  have good (a) (ha : Tower f a) : nice a := by
    induction ha with
    | @step a _ ih =>
      intro b t _ n
      have k := (cmp a ih b t).resolve_right n
      by_cases m : Inc a b
      · have e : b = a := funext fun p => propext ⟨k p,m p⟩
        rw [e]; exact fun _ h => h
      · exact (ih b t k m).trans (more _)
    | @sup F _ _ ih =>
      intro b t _ n
      apply Classical.byContradiction
      intro bad
      apply n
      rintro p ⟨c,hc,m⟩
      by_cases k : Inc c b
      · exact k p m
      · have l := (cmp c (ih c hc) b t).resolve_right fun h => k ((more _).trans h)
        exact False.elim (bad fun q h => ⟨c,hc,ih c hc b t l k q h⟩)
  have ch : Chain (Tower f) := fun a b ha hb =>
    (cmp a (good a ha) b hb).symm.imp_left fun m => (more _).trans m
  have top : Tower f (joinAll (Tower f)) := Tower.sup ch fun _ ha => ha
  exact ⟨_,top,funext fun p => propext ⟨fun h => ⟨_,.step top,h⟩,more _ p⟩⟩

abbrev Test (I : Type) := I → Prop
def Holds (l : List (Test I)) (i : I) := ∀ p ∈ l, p i
def FIP (S : Test I → Prop) := ∀ l : List (Test I), (∀ p ∈ l, S p) → ∃ i, Holds l i
structure Ultra (I : Type) where
  big : Test I → Prop
  top : big (fun _ => True)
  mono {p q} : big p → (∀ i, p i → q i) → big q
  meet {p q} : big p → big q → big (fun i => p i ∧ q i)
  flip (p) : big (fun i => ¬ p i) ↔ ¬ big p

theorem extend {S : Test I → Prop} (h : FIP S) : ∃ U : Ultra I, Inc S U.big := by
  classical
  let ok := fun a : Test I → Prop => FIP (fun p => S p ∨ a p)
  have step (a) : ∃ b, Inc a b ∧ (ok a → ok b) ∧
      (ok a → b = a → ∀ c, ok c → Inc a c → Inc c a) := by
    by_cases ex : ∃ c, ok c ∧ Inc a c ∧ ¬Inc c a
    · obtain ⟨c,k,m,n⟩ := ex
      exact ⟨c,m,fun _ => k,fun _ e => False.elim (n (e ▸ fun _ h => h))⟩
    · exact ⟨a,fun _ h => h,id,fun _ _ c k m => Classical.byContradiction
        fun n => ex ⟨c,k,m,n⟩⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice step
  obtain ⟨a,ta,fa⟩ := fixed (f:=f) fun b => (hf b).1
  have ho : ok a := by
    clear fa
    induction ta with
    | @step b _ ih => exact (hf b).2.1 ih
    | @sup F ch _ ih =>
      intro l k
      by_cases ex : ∃ c, F c
      · obtain ⟨c,hc⟩ := ex
        suffices hit : ∃ b, F b ∧ ∀ p ∈ l, S p ∨ b p by
          obtain ⟨b,hb,z⟩ := hit
          exact ih b hb l z
        induction l with
        | nil => exact ⟨c,hc,by simp⟩
        | cons p l ind =>
          obtain ⟨b,hb,z⟩ := ind fun q m => k q (.tail _ m)
          rcases k p (.head _) with m|⟨d,hd,m⟩
          · exact ⟨b,hb,List.forall_mem_cons.mpr ⟨.inl m,z⟩⟩
          · rcases ch b d hb hd with e|e
            · exact ⟨d,hd,List.forall_mem_cons.mpr ⟨.inr m,fun q hq =>
                (z q hq).imp_right (e q)⟩⟩
            · exact ⟨b,hb,List.forall_mem_cons.mpr ⟨.inr (e _ m),z⟩⟩
      · exact h l fun p m => (k p m).resolve_right fun ⟨c,hc,_⟩ => ex ⟨c,hc⟩
  have good : FIP a := fun l g => ho l fun p m => .inr (g p m)
  have introA (p : Test I) (k : ∀ l : List (Test I),
      (∀ q ∈ l, S q ∨ a q) → ∃ i, Holds l i ∧ p i) : a p := by
    let c := fun q => a q ∨ q = p
    have hc : ok c := by
      intro l g
      let l' := l.filter (fun q => decide (q ≠ p))
      obtain ⟨i,m,e⟩ := k l' fun q hq => by
        obtain ⟨hq,n⟩ := List.mem_filter.mp hq
        exact (g q hq).imp_right fun hh => hh.resolve_right (of_decide_eq_true n)
      exact ⟨i,fun q hq => by
        by_cases f : q=p
        · exact f.symm ▸ e
        · exact m q (List.mem_filter.mpr ⟨hq,decide_eq_true f⟩)⟩
    exact (hf a).2.2 ho fa c hc (fun _ m => .inl m) p (.inr rfl)
  have ext : Inc S a := by
    intro p hp
    apply introA
    intro l k
    obtain ⟨i,g⟩ := ho (p::l) (List.forall_mem_cons.mpr ⟨.inl hp,k⟩)
    exact ⟨i,fun q m => g q (.tail _ m),g p (.head _)⟩
  refine ⟨⟨a,?_,?_,?_,?_⟩,ext⟩
  · apply introA
    intro l k
    obtain ⟨i,g⟩ := ho l k
    exact ⟨i,g,trivial⟩
  · intro p q hp m
    apply introA
    intro l k
    obtain ⟨i,g⟩ := ho (p::l) (List.forall_mem_cons.mpr ⟨.inr hp,k⟩)
    exact ⟨i,fun t ht => g t (.tail _ ht),m i (g p (.head _))⟩
  · intro p q hp hq
    apply introA
    intro l k
    obtain ⟨i,g⟩ := ho (p::q::l) (List.forall_mem_cons.mpr
      ⟨.inr hp,List.forall_mem_cons.mpr ⟨.inr hq,k⟩⟩)
    exact ⟨i,fun t ht => g t (.tail _ (.tail _ ht)),g p (.head _),g q (.tail _ (.head _))⟩
  · intro p
    constructor
    · intro n m
      obtain ⟨i,g⟩ := good [p,fun i => ¬ p i] (by simp [n,m])
      exact g _ (.tail _ (.head _)) (g p (.head _))
    · intro n
      apply introA
      intro l k
      apply Classical.byContradiction
      intro bad
      apply n
      apply introA
      intro m b
      obtain ⟨i,g⟩ := ho (l++m) (by simp only [List.forall_mem_append]; exact ⟨k,b⟩)
      exact ⟨i,fun p a => g p (List.mem_append_right _ a),Classical.byContradiction fun c =>
        bad ⟨i,fun p a => g p (List.mem_append_left _ a),c⟩⟩

namespace Ultra
variable (u : Ultra I) {p q : Test I}
theorem every (h : ∀ i, p i) : u.big p := u.mono u.top fun i _ => h i
theorem both : u.big (fun i => p i ∧ q i) ↔ u.big p ∧ u.big q :=
  ⟨fun h => ⟨u.mono h fun _ k => k.1,u.mono h fun _ k => k.2⟩,fun h => u.meet h.1 h.2⟩
theorem mp (h : u.big p) (e : u.big (fun i => p i → q i)) : u.big q :=
  u.mono (u.meet h e) fun _ k => k.2 k.1
theorem congr (e : u.big (fun i => p i ↔ q i)) : u.big p ↔ u.big q :=
  ⟨fun h => u.mp h (u.mono e fun _ k => k.mp),fun h => u.mp h (u.mono e fun _ k => k.mpr)⟩
theorem either : u.big (fun i => p i ∨ q i) ↔ u.big p ∨ u.big q := by
  constructor
  · intro h
    by_cases k : u.big p
    · exact .inl k
    · exact .inr (u.mono (u.meet h ((u.flip _).mpr k)) fun _ e => e.1.resolve_left e.2)
  · rintro (k|k)
    · exact u.mono k fun _ e => .inl e
    · exact u.mono k fun _ e => .inr e
theorem all [Few A] {f : A → Test I} (h : ∀ a, u.big (f a)) :
    u.big (fun i => ∀ a, f a i) := by
  obtain ⟨l,hl⟩ := Few.cover (V:=A)
  suffices b : u.big (fun i => ∀ a ∈ l, f a i) from u.mono b fun _ k a => k a (hl a)
  clear hl
  induction l with
  | nil => exact u.every (by simp)
  | cons a l ih => exact u.mono (u.meet (h a) ih) fun _ k => List.forall_mem_cons.mpr k
theorem impossible : ¬u.big (fun _ => False) :=
  fun h => (u.flip (fun _ => True)).mp (u.mono h fun _ e => False.elim e) u.top
end Ultra
end FiniteBasis.BA
