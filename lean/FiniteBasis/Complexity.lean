import FiniteBasis.Certificate
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}

theorem E.guard (h : E C r P) (c : Prop) : E C r (fun x => c → P x) := by
  by_cases a : c
  · exact h.iff fun _ => by simp [a]
  · exact E.top.iff fun _ => by simp [a]
theorem U.guard (h : U C r P) (c : Prop) : U C r (fun x => c → P x) := by
  by_cases a : c
  · exact h.iff fun _ => by simp [a]
  · exact (E.top.openU).iff fun _ => by simp [a]
theorem U.all [Few V] {p : V → X → Prop} (h : ∀ i, U C r (p i)) :
    U C r (fun x => ∀ i, p i x) :=
  (E.some (p:=fun i x => ¬ p i x) h).iff fun _ => by simp
theorem U.some [Few V] {p : V → X → Prop} (h : ∀ i, U C r (p i)) :
    U C r (fun x => ∃ i, p i x) :=
  (E.all (p:=fun i x => ¬ p i x) h).iff fun _ => by simp
theorem E.co (h : E C r P) : U C r (fun x => ¬ P x) := h.iff fun _ => by simp

namespace Play
variable {m : Nat} {G : Hits D V W m} {k : Fin m}
    {R : Ext (V → D) W D → Prop} {t : X → Tail m V → D}
    {q : X → V → D} {a : X → Advice m V → D}
abbrev Run (X D V W : Type) (m : Nat) := Ext X (Tape m V W) D
def run (f : X → D) (z : Run X D V W m) := play (f z.1) z.2
theorem runSub (hf : T C f) : Sub cols (bind C (Tape m V W)) (run f) := by
  intro t h
  cases h with
  | size => exact hf.wk
  | ask j i => exact slot (V:=Tape m V W) (.inl (j,i))
  | reply j i => exact slot (V:=Tape m V W) (.inr (j,i))
theorem preE [Few V] (hr : U (bind (plain D V) W) (s+1) R) (g : Rules s R G)
    (hf : T C f) (ht : ∀ i, T C (fun x => t x i)) (k : Fin m) (p : Fin m → Prop) :
    E (bind C (Tape m V W)) (s+2) (fun z =>
      sameTail k (t z.1) (run f z) ∧
      (∀ j, p j → R ((run f z).x j,(run f z).w j)) ∧ miss G k (run f z)) := by
  let A := bind C (Tape m V W)
  have st : E A (s+2) (fun z => sameTail k (t z.1) (run f z)) := by
    refine E.all (p:=fun j (z : Run X D V W m) =>
      k < j → ∀ i, z.2 (.inl (j,i)) = t z.1 (j,i)) ?_
    intro j
    apply E.guard
    exact E.all (p:=fun i (z : Run X D V W m) => z.2 (.inl (j,i)) = t z.1 (j,i))
      (fun i => E.eq (slot _) (ht _).wk)
  have past : E A (s+2) (fun z => ∀ j, p j → R ((run f z).x j,(run f z).w j)) := by
    refine E.all (p:=fun j (z : Run X D V W m) =>
      p j → R ((run f z).x j,(run f z).w j)) ?_
    intro j
    have Xj : Sub (plain D V) A (fun z => (run f z).x j) := by
      rintro _ ⟨i,rfl⟩; exact slot (V:=Tape m V W) (.inl (j,i))
    exact (hr.next.sub (Xj.pair (v:=fun z => (run f z).w j)
      (fun i => slot (V:=Tape m V W) (.inr (j,i))))).guard _
  have bad : E A (s+2) (fun z => miss G k (run f z)) := by
    refine E.all (p:=fun j (z : Run X D V W m) => j ≤ k → ¬ G j (run f z)) ?_
    exact fun j => (E.sub (P:=fun z => ¬ G j z) (g.test j).2 (runSub hf)).guard _
  exact st.and (past.and bad)

variable [Few V] [Few W]
theorem covU (hr : U (bind (plain D V) W) (s+1) R) (g : Rules s R G)
    (hf : T C f) (ht : ∀ i, T C (fun x => t x i)) (k : Fin m) :
    U C (s+2) (fun x => cov R G (f x) k (t x)) :=
  (E.ex hf (preE hr g hf ht k (fun j => j ≤ k))).co
theorem minU (hr : U (bind (plain D V) W) (s+1) R) (g : Rules s R G)
    (hf : T C f) (ht : ∀ i, T C (fun x => t x i)) (k : Fin m) :
    U C (s+3) (fun x => minimal R G (f x) k (t x)) := by
  have neg : U C (s+3) (fun x => ∀ j, j < k → ¬ ∃ v, Box (f x) v ∧ cov R G (f x) j v) := by
    apply U.all (p:=fun j x => j < k → ¬ ∃ v, Box (f x) v ∧ cov R G (f x) j v)
    intro j
    exact (E.ex hf (covU hr g hf.wk (t:=Prod.snd) (fun i => slot i) j).next).co.guard _
  exact ((covU hr g hf ht k).lift (by omega)).and neg
theorem admissU (hr : U (bind (plain D V) W) (s+1) R) (g : Rules s R G)
    (hf : T C f) (ha : ∀ i, T C (fun x => a x i)) :
    U C (s+3) (fun x => admiss R G (f x) (a x)) := by
  have ht : ∀ i, T C (fun x => tail (a x) i) := fun i => ha (.inr i)
  apply U.and (U.box (v:=fun x => tail (a x)) hf ht)
  exact U.some (p:=fun (k : Fin m) x =>
    tag (a x) = num D k.val ∧ minimal R G (f x) k (tail (a x)))
    (fun k => (E.eq (ha (.inl ())) (T.numeral k.val)).openU.and (minU hr g hf ht k))

theorem rejectE (hr : U (bind (plain D V) W) (s+1) R) (g : Rules s R G)
    (hf : T C f) (ht : ∀ i, T C (fun x => t x i)) (k : Fin m)
    (hq : ∀ i, T C (fun x => q x i)) :
    E C (s+2) (fun x => reject R G (f x) k (t x) (q x)) := by
  have eq : E (bind C (Tape m V W)) (s+2) (fun z => ∀ i, z.2 (.inl (k,i)) = q z.1 i) :=
    E.all (p:=fun i (z : Run X D V W m) => z.2 (.inl (k,i)) = q z.1 i)
      (fun i => E.eq (slot _) (hq i).wk)
  exact E.ex hf (eq.and (preE hr g hf ht k (fun j => j < k)))
theorem testE (hr : U (bind (plain D V) W) (s+1) R) (g : Rules s R G)
    (hf : T C f) (ha : ∀ i, T C (fun x => a x i)) (hq : ∀ i, T C (fun x => q x i)) :
    E C (s+2) (fun x => testNo R G (f x) (a x) (q x)) :=
  E.some (p:=fun (k : Fin m) x =>
    tag (a x) = num D k.val ∧ reject R G (f x) k (tail (a x)) (q x))
    (fun k => (E.eq (ha (.inl ())) (T.numeral k.val)).and
      (rejectE hr g hf (t:=fun x => tail (a x)) (fun i => ha (.inr i)) k hq))
end Play
end FiniteBasis.BA
