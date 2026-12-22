import FiniteBasis.Division
/-! Raw selector sums suffice if the upper bound may be a separate
public parameter. It can be chosen by a term for every finite diagram. -/
namespace FiniteBasis.BA
open Ar Lean.Grind
variable {D : Type} [Ar D] {X Y Z V W : Type}
  {C : Ctx D X} {B : Ctx D Y} {f g : X → D} {r s : Nat} {P Q : X → Prop}

open Selectors
noncomputable section
namespace Tables
def den : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*den n
theorem denPos (n : Nat) : 1 ≤ den n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih
theorem denDiv {n d : Nat} (h : 0 < d) (k : d ≤ n) : d ∣ den n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [den]
    by_cases m : d = n+1
    · exact ⟨den n,by rw [m]⟩
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _
def scale (n : Nat) (b : D) := num D (den n) * b
def quot (n : Nat) (b : D) (d : Nat) := num D (den n / d) * b
theorem size (n : Nat) (b : D) : b ≤ scale n b := by
  apply grow
  have e : num D 1 = 1 := by rw [numS,num0,Semiring.add_comm,Semiring.add_zero]
  exact e ▸ (numLe (D:=D) (denPos n))
theorem divs {n k : Nat} (h : k ≤ n) (b : D) :
    Divisions k (scale n b) (quot n b) := by
  intro d hd hk
  unfold scale quot
  have m : num D (den n) = num D d * num D (den n / d) := by
    unfold num
    rw [← Semiring.natCast_mul,Nat.mul_div_cancel' (denDiv hd (by omega))]
  rw [m,Semiring.mul_assoc]
  rfl

theorem termProd {h : Nat} (l : List (Fin h)) (v : X → Fin h → D)
    (hv : ∀ i, T C (fun x => v x i)) : T C (fun x => prod l (v x)) := by
  induction l with
  | nil => exact T.one
  | cons i l ih => exact (hv i).mul ih
theorem termSum {h : Nat} (l : List (Fin h)) (v : X → Fin h → D)
    (hv : ∀ i, T C (fun x => v x i)) : T C (fun x => sum l (v x)) := by
  induction l with
  | nil => exact T.zero
  | cons i l ih => exact (hv i).add ih

theorem termCode {h : Nat} {e : X → Nat → D} {v : X → Fin h → D}
    (hd : T C f) (he : ∀ i, T C (fun x => e x i)) (hv : ∀ i, T C (fun x => v x i)) :
    T C (fun x => code (f x) (e x) (v x)) := by
  unfold code
  apply termSum
  intro i
  apply (hv i).mul
  unfold selector
  apply termProd
  intro k
  unfold factor
  by_cases a : i = k
  · simp only [a,ite_true]; exact T.one
  simp only [a,ite_false]
  apply (T.one.add ((T.numeral (k.val+1)).mul hd)).mul
  unfold inv
  by_cases m : i < k
  · simp only [m,ite_true]
    exact ((T.numeral _).mul (T.numeral _)).mul (he _)
  · simp only [m,ite_false]
    exact (((T.numeral _).mul (T.numeral _)).mul (he _)).mul ((T.numeral _).mul hd)

def get (h : IE D (s+1)) (d c j : D) := residue h c ((j+1)*d)
theorem correct (h : IE D (s+1)) {k : Nat} {d b : D} {e : Nat → D} {v : Fin k → D}
    (hd : b ≤ d) (he : Divisions k d e) (hv : Box b v) (i : Fin k) :
    get h d (code d e v) (num D i.val) = v i := by
  have p : 1 ≤ num D (i.val+1) := by
    rw [numS]; exact addR _ _
  have small := trans (hv i) (trans hd (grow p d))
  unfold get
  rw [← numS]
  apply residue_cong h _ (codeCorrect he v i)
  rw [Semiring.add_comm 1]
  exact ltN (up small)
theorem codeMono {k : Nat} (d : D) (e : Nat → D) {v : Fin k → D} {b : D} (hv : Box b v) :
    code d e v ≤ code d e (fun _ : Fin k => b) := by
  unfold code
  generalize List.finRange k = l
  induction l with
  | nil => exact refl _
  | cons i _ ih => exact addMono (mulMono (hv i) (refl _)) ih
def cap (m k : Nat) (b : D) :=
  code (scale m b) (quot m b) (fun _ : Fin k => b)
theorem tcap (m k : Nat) (hb : T C f) : T C (fun x => cap m k (f x)) :=
  termCode (v:=fun x (_ : Fin k) => f x) (e:=fun x => quot m (f x))
    ((T.numeral (den m)).mul hb) (fun _ => (T.numeral _).mul hb) (fun _ => hb)
theorem roof (m : Nat) (hb : T C f) :
    ∃ b, T C b ∧ ∀ x k, k ≤ m → cap m k (f x) ≤ b x := by
  obtain ⟨b,t,h⟩ := finiteBound (v:=fun i : Fin (m+1) => fun x => cap m i.val (f x))
    (fun i => ⟨_,tcap m i.val hb,fun _ => refl _⟩)
  exact ⟨b,t,fun x k hk => h x ⟨k,by omega⟩⟩
end Tables
end
end FiniteBasis.BA
