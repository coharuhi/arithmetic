import FiniteBasis.Family
/-! Full first-order transfer, including unbounded quantification. -/
namespace FiniteBasis.BA.FO
open Ar
noncomputable section
namespace Family
variable {I V W : Type} {L : Family I}

def Match (L : Family I) (x : V → L.K) (y : (i : I) → V → (L.M i).D) :=
  ∀ v, Ev (x v) (fun i => y i v)
variable {x : V → L.K} {y : (i : I) → V → (L.M i).D}
theorem Match.pair {w : W → L.K} {z : (i : I) → W → (L.M i).D}
    (h : Match L x y) (k : Match L w z) :
    Match L (Sum.elim x w) (fun i => Sum.elim (y i) (z i)) := by
  rintro (v|j)
  · exact h v
  · exact k j
theorem term (t : Term V) (h : Match L x y) :
    Ev (t.val x) (fun i => t.val (y i)) := by
  induction t with
  | var i => exact h i
  | zero => exact ev0
  | one => exact ev1
  | add _ _ p q => exact p.add q
  | mul _ _ p q => exact p.mul q

theorem choose {A : I → Type} (z : ∀ i, A i) {P : (i : I) → A i → Prop}
    (h : L.u.big (fun i => ∃ a, P i a)) :
    ∃ a : (i : I) → A i, L.u.big (fun i => P i (a i)) := by
  classical
  have g : ∀ i, ∃ a, (∃ t, P i t) → P i a := by
    intro i
    by_cases b : ∃ t, P i t
    · exact ⟨_,fun _ => b.choose_spec⟩
    · exact ⟨z i,fun e => False.elim (b e)⟩
  obtain ⟨f,k⟩ := Classical.axiomOfChoice g
  exact ⟨f,L.u.mono h k⟩

theorem los (φ : Form V) (h : Match L x y) :
    φ.sat x ↔ L.u.big (fun i => φ.sat (y i)) := by
  induction φ with
  | le a b => exact (term a h).le (term b h)
  | nle a b => exact (not_congr ((term a h).le (term b h))).trans (L.u.flip _).symm
  | and _ _ p q => exact (and_congr (p h) (q h)).trans L.u.both.symm
  | or _ _ p q => exact (or_congr (p h) (q h)).trans L.u.either.symm
  | neg _ p => exact (not_congr (p h)).trans (L.u.flip _).symm
  | @block V W _ t b p =>
    simp only [Form.sat]
    constructor
    · rintro ⟨w,hw,k⟩
      let z := fun i j => rep (w j) i
      have g : Match L w z := fun _ => self _
      have large := L.u.all (f:=fun j i => z i j ≤ t.val (y i))
        fun j => ((g j).le (term t h)).mp (hw j)
      have good := (p (h.pair g)).mp k
      exact L.u.mono (L.u.meet large good) fun i a => ⟨z i,a.1,a.2⟩
    · intro a
      obtain ⟨z,k⟩ := choose (L:=L) (A:=fun i => W → (L.M i).D)
        (P:=fun i w => Box (t.val (y i)) w ∧ b.sat (Sum.elim (y i) w)) (fun _ _ => 0) a
      let w := fun j => obj (L:=L) (fun i => z i j)
      have g : Match L w z := fun _ => ofMk _
      exact ⟨w,fun j => ((g j).le (term t h)).mpr (L.u.mono k fun _ e => e.1 j),
        (p (h.pair g)).mpr (L.u.mono k fun _ e => e.2)⟩
  | exists' b p =>
    simp only [Form.sat]
    constructor
    · rintro ⟨w,k⟩
      have g : Match L (fun _ : Unit => w) (fun i _ => rep w i) := fun _ => self _
      exact L.u.mono ((p (h.pair g)).mp k) fun i a => ⟨rep w i,a⟩
    · intro a
      obtain ⟨z,k⟩ := choose (L:=L) (A:=fun i => (L.M i).D)
        (P:=fun i w => b.sat (Sum.elim (y i) (fun _ => w))) (fun _ => 0) a
      have g : Match L (fun _ : Unit => obj z) (fun i _ => z i) := fun _ => ofMk _
      exact ⟨_,(p (h.pair g)).mpr k⟩

theorem induction {P : L.K → Prop} {Q : (i : I) → (L.M i).D → Prop}
    (h : ∀ x v, Ev x v → (P x ↔ L.u.big (fun i => Q i (v i))))
    (a : L.u.big (fun i => Ind (Q i))) : Ind P := by
  classical
  intro z step t
  have g : L.u.big (fun i => ∀ y, Q i y → Q i (y+1)) := by
    apply Classical.byContradiction
    intro n
    have u := (L.u.flip _).mpr n
    have k : L.u.big (fun i => ∃ y, Q i y ∧ ¬ Q i (y+1)) :=
      L.u.mono u fun i b => by simpa using b
    obtain ⟨v,hv⟩ := choose (L:=L) (A:=fun i => (L.M i).D)
      (P:=fun i y => Q i y ∧ ¬ Q i (y+1)) (fun _ => 0) k
    have p := (h _ _ (ofMk (L:=L) v)).mpr (L.u.mono hv fun _ e => e.1)
    have q := (h _ _ ((ofMk (L:=L) v).add ev1)).mp (step _ p)
    exact L.u.impossible (L.u.mono (L.u.meet hv q) fun _ e => e.1.2 e.2)
  have b := (h _ _ ev0).mp z
  exact (h _ _ (self t)).mpr (L.u.mono (L.u.meet a (L.u.meet b g))
    fun i m => m.1 m.2.1 m.2.2 (rep t i))

theorem inductionLimit (L : Family I)
    (h : ∀ r, L.u.big (fun i => Fragment (L.M i).D r)) :
    BoundedInduction L.K := by
  intro V φ e x
  let y := fun i v => rep (x v) i
  have hx : Match L x y := fun _ => self _
  refine induction (P:=sectionAt φ x) (L:=L) (Q:=fun i => sectionAt φ (y i)) ?_ ?_
  · intro a v hv
    have g : Match L (fun _ : Unit => a) (fun i _ => v i) := fun _ => hv
    exact los φ (hx.pair g)
  · exact L.u.mono (h φ.rank) fun i k => k V φ ⟨e,Nat.le_refl _⟩ (y i)
end Family
end
end FiniteBasis.BA.FO
