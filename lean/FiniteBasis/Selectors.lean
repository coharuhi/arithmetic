import Std

/-! A fixed finite residue table in an arbitrary commutative semiring.
No subtraction, exponentiation function or induction in the model is used. -/
namespace FiniteBasis.Selectors
open Lean.Grind
attribute [local instance] Semiring.natCast
universe u
variable {R : Type u} [CommSemiring R] {h : Nat}

def Cong (q x y : R) : Prop := ∃ a b, x + q*a = y + q*b

theorem Cong.refl (q x : R) : Cong q x x := ⟨0, 0, rfl⟩

theorem Cong.add {q x y z t : R} (a : Cong q x y) (b : Cong q z t) :
    Cong q (x+z) (y+t) := by
  obtain ⟨u,v,hu⟩ := a
  obtain ⟨w,r,hw⟩ := b
  refine ⟨u+w, v+r, ?_⟩
  calc
    _ = (x+q*u)+(z+q*w) := by grind
    _ = (y+q*v)+(t+q*r) := by rw [hu, hw]
    _ = _ := by grind

theorem Cong.mul {q x y z t : R} (a : Cong q x y) (b : Cong q z t) :
    Cong q (x*z) (y*t) := by
  obtain ⟨u,v,hu⟩ := a
  obtain ⟨w,r,hw⟩ := b
  refine ⟨u*z+x*w+q*u*w, v*t+y*r+q*v*r, ?_⟩
  calc
    _ = (x+q*u)*(z+q*w) := by grind
    _ = (y+q*v)*(t+q*r) := by rw [hu, hw]
    _ = _ := by grind

def idx (i : Fin h) : R := NatCast.natCast (i.val+1)
def modulus (D : R) (i : Fin h) : R := 1 + idx i * D

/-- At each positive standard gap d below h we need an exact quotient of D by d. -/
def Divisions (h : Nat) (D : R) (e : Nat → R) : Prop :=
  ∀ d, 0 < d → d < h → D = NatCast.natCast d * e d

def inv (D : R) (e : Nat → R) (i k : Fin h) : R :=
  if i < k then idx i * idx i * e (k.val-i.val)
  else idx i * idx i * e (i.val-k.val) * (idx i * D)

theorem inverse {D : R} {e : Nat → R} (d : Divisions h D e)
    (i k : Fin h) (hne : k ≠ i) :
    Cong (modulus D i) (modulus D k * inv D e i k) 1 := by
  unfold inv modulus
  split
  · have eq : (idx k : R) = idx i + NatCast.natCast (k.val-i.val) := by
      unfold idx
      rw [← Semiring.natCast_add, show i.val+1+(k.val-i.val) = k.val+1 by omega]
    refine ⟨1, idx i * idx k * e (k.val-i.val), ?_⟩
    rw [eq, d (k.val-i.val) (by omega) (by omega)]
    grind
  · have eq : (idx i : R) = idx k + NatCast.natCast (i.val-k.val) := by
      unfold idx
      rw [← Semiring.natCast_add, show k.val+1+(i.val-k.val) = i.val+1 by omega]
    refine ⟨idx i * idx k * e (i.val-k.val) + 1,
      (1+idx k * D) * (idx i * idx i * e (i.val-k.val)), ?_⟩
    rw [eq, d (i.val-k.val) (by omega) (by omega)]
    grind

def prod (l : List (Fin h)) (f : Fin h → R) : R := l.foldr (fun i z => f i * z) 1
def sum (l : List (Fin h)) (f : Fin h → R) : R := l.foldr (fun i z => f i + z) 0

def factor (D : R) (e : Nat → R) (i k : Fin h) : R :=
  if i = k then 1 else modulus D k * inv D e i k

def selector (D : R) (e : Nat → R) (i : Fin h) : R :=
  prod (List.finRange h) (factor D e i)

def code (D : R) (e : Nat → R) (v : Fin h → R) : R :=
  sum (List.finRange h) (fun i => v i * selector D e i)

theorem prodFactor (f : Fin h → R) (i : Fin h) (l : List (Fin h)) (hi : i ∈ l) :
    ∃ t, prod l f = f i * t := by
  induction l with
  | nil => simp at hi
  | cons k ks ih =>
    change ∃ t, f k * prod ks f = f i * t
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact ⟨_, rfl⟩
    · obtain ⟨u,hu⟩ := ih hmem
      refine ⟨f k * u, ?_⟩
      rw [hu]
      grind

theorem onRow {D : R} {e : Nat → R} (d : Divisions h D e) (i : Fin h) :
    Cong (modulus D i) (selector D e i) 1 := by
  unfold selector
  generalize List.finRange h = l
  induction l with
  | nil => exact Cong.refl _ _
  | cons k ks ih =>
    have step : Cong (modulus D i) (factor D e i k) 1 := by
      unfold factor
      split
      · exact Cong.refl _ _
      · exact inverse d i k (by omega)
    rw [← Semiring.one_mul (1 : R)]
    exact step.mul ih

theorem offRow (D : R) (e : Nat → R) (i k : Fin h) (hne : k ≠ i) :
    Cong (modulus D i) (selector D e k) 0 := by
  obtain ⟨u, hu⟩ := prodFactor (factor D e k) i _ (List.mem_finRange i)
  unfold selector
  rw [hu, factor, ite_eq_right hne]
  exact ⟨0, inv D e k i * u, by grind⟩

private theorem sumRow (q : R) (i : Fin h) (f : Fin h → R) (v : R)
    (yes : Cong q (f i) v) (no : ∀ k, k ≠ i → Cong q (f k) 0)
    (l : List (Fin h)) (nd : l.Nodup) :
    Cong q (sum l f) (if i ∈ l then v else 0) := by
  induction l with
  | nil => simp only [List.not_mem_nil, ite_false]; exact Cong.refl _ _
  | cons k ks ih =>
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp nd
    have tail := ih distinct
    change Cong q (f k + sum ks f) _
    by_cases he : k = i
    · subst k
      rw [ite_eq_right absent] at tail
      rw [ite_eq_left (List.mem_cons_self ..), ← Semiring.add_zero v]
      exact yes.add tail
    · simp only [List.mem_cons, Ne.symm he, false_or]
      have both := (no k he).add tail
      rw [Semiring.add_comm 0, Semiring.add_zero] at both
      exact both

/-- The unreduced expression used, in particular, for free parameters. -/
theorem codeCorrect {D : R} {e : Nat → R} (d : Divisions h D e)
    (v : Fin h → R) (i : Fin h) : Cong (modulus D i) (code D e v) (v i) := by
  have yes := (Cong.refl (modulus D i) (v i)).mul (onRow d i)
  rw [Semiring.mul_one] at yes
  have no : ∀ k, k ≠ i → Cong (modulus D i) (v k * selector D e k) 0 := by
    intro k hk
    have hh := (Cong.refl (modulus D i) (v k)).mul (offRow D e i k hk)
    rwa [Semiring.mul_zero] at hh
  have hs := sumRow (modulus D i) i (fun k => v k * selector D e k) (v i)
    yes no _ (List.nodup_finRange h)
  rw [ite_eq_left (List.mem_finRange i)] at hs
  exact hs

def entire (D : R) (h : Nat) : R := prod (List.finRange h) (modulus D)

/-- The only division facts needed. Division at an arbitrary nonpositive
modulus is never required. -/
def Division [LT R] (q : R) : Prop :=
  (∀ x, ∃ t r, x = r + q*t ∧ r < q) ∧
  (∀ a b r s, r < q → s < q → r + q*a = s + q*b → r = s)

/-- Reducing the explicit code by the product preserves every row.
All products and sums are formed by lists of externally finite length. -/
theorem boundedCode [LT R] {D : R} {e : Nat → R} (d : Divisions h D e)
    (v : Fin h → R) (small : ∀ i, v i < modulus D i)
    (bigDiv : Division (entire D h)) (rowDiv : ∀ i : Fin h, Division (modulus D i)) :
    ∃ c, c < entire D h ∧ ∀ i, ∃ t, c = v i + modulus D i * t := by
  obtain ⟨z, c, hc, lt⟩ := bigDiv.1 (code D e v)
  refine ⟨c, lt, ?_⟩
  intro i
  obtain ⟨t,r,hr,lt'⟩ := (rowDiv i).1 c
  obtain ⟨a,b,eq⟩ := codeCorrect d v i
  obtain ⟨u,hu⟩ := prodFactor (modulus D) i _ (List.mem_finRange i)
  change entire D h = modulus D i * u at hu
  have result : r = v i := by
    apply (rowDiv i).2 (t+u*z+a) b r (v i) lt' (small i)
    rw [← eq, hc, hu, hr]
    grind
  exact ⟨t, by rw [← result, hr]⟩

end FiniteBasis.Selectors
