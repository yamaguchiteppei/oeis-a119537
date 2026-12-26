/-!
# Matrices of consecutive denumerants are singular (OEIS A119537)

`P as m` is the number of partitions of `m` into parts taken from the list `as`
(a repeated entry counts as a different kind of part).
The `n × n` matrix of the first `n²` values has entry `P as (n * i + j)` in row `i`, column `j`.

* `singular_of_sum_lt`: for all positive parts and `n > as.sum`, every alternating multilinear
  function of the rows, such as the determinant, vanishes on this matrix.
* `A119537`: for the parts 1, 2, 5 the same holds for all `n > 7`.

Lean core only: no Mathlib, no `sorry`.
-/

namespace Denumerant

/-! ## Denumerants -/

/-- Partitions of `m` into parts from the list: sum over the number `z` of copies of `a`. -/
def P : List Nat → Nat → Int
  | [], m => if m = 0 then 1 else 0
  | a :: t, m => ((List.range (m / a + 1)).map fun z => P t (m - a * z)).sum

/-- A000115, the number of partitions into parts 1, 2, 5. -/
example : (List.range 16).map (P [1, 2, 5]) = [1,1,2,2,3,4,5,6,7,8,10,11,13,14,16,18] := by
  decide +kernel

/-- Either no part `a` is used, or one can be removed. -/
theorem P_step (a : Nat) (t : List Nat) (ha : 0 < a) (m : Nat) :
    P (a :: t) (m + a) = P t (m + a) + P (a :: t) m := by
  have h1 : (m + a) / a + 1 = (m / a + 1) + 1 := by rw [Nat.add_div_right _ ha]
  have h2 : ∀ z, m + a - a * (z + 1) = m - a * z := by
    intro z; rw [Nat.mul_add, Nat.mul_one]; omega
  simp only [P]
  rw [h1, List.range_succ_eq_map (n := m / a + 1)]
  simp only [List.map_cons, List.map_map, List.sum_cons, Nat.mul_zero, Nat.sub_zero]
  congr 2
  apply List.map_congr_left
  intro z _
  simp only [Function.comp, Nat.succ_eq_add_one, h2]

/-! ## Difference operators -/

/-- `Δ a f m = f (m + a) - f m`. -/
def Δ (a : Nat) (f : Nat → Int) : Nat → Int := fun m => f (m + a) - f m

/-- Apply `Δ (n * a)` for every `a` in the list. -/
def Δs (n : Nat) : List Nat → (Nat → Int) → (Nat → Int)
  | [], f => f
  | a :: t, f => Δs n t (Δ (n * a) f)

theorem Δs_zero (n : Nat) (as : List Nat) : ∀ f : Nat → Int, (∀ m, f m = 0) →
    ∀ m, Δs n as f m = 0 := by
  induction as with
  | nil => intro f h m; exact h m
  | cons a t ih => intro f h m; exact ih _ (fun k => by simp [Δ, h]) m

theorem Δs_add (n : Nat) (as : List Nat) : ∀ (f g : Nat → Int) (m : Nat),
    Δs n as (fun k => f k + g k) m = Δs n as f m + Δs n as g m := by
  induction as with
  | nil => intros; rfl
  | cons a t ih =>
    intro f g m
    have : Δ (n * a) (fun k => f k + g k) = fun k => Δ (n * a) f k + Δ (n * a) g k := by
      funext k; simp only [Δ]; omega
    simp only [Δs]; rw [this]; exact ih _ _ m

theorem Δs_shift (n : Nat) (as : List Nat) : ∀ (f : Nat → Int) (c m : Nat),
    Δs n as (fun k => f (k + c)) m = Δs n as f (m + c) := by
  induction as with
  | nil => intros; rfl
  | cons a t ih =>
    intro f c m
    have : Δ (n * a) (fun k => f (k + c)) = fun k => Δ (n * a) f (k + c) := by
      funext k; simp only [Δ]; rw [Nat.add_right_comm]
    simp only [Δs]; rw [this]; exact ih _ c m

/-- The key step (`x^a - 1` divides `x^(n a) - 1`): if the differences with steps `a` kill `f`,
so do the differences with steps `n * a`. -/
theorem Δs_scale (n : Nat) (as : List Nat) : ∀ f : Nat → Int,
    (∀ m, Δs 1 as f m = 0) → ∀ m, Δs n as f m = 0 := by
  induction as with
  | nil => intro f h m; exact h m
  | cons a t ih =>
    intro f h m
    have h0 : ∀ m, Δs n t (Δ a f) m = 0 := by
      apply ih; intro k; have := h k; simpa [Δs] using this
    have tele : ∀ r m, Δs n t (Δ (r * a) f) m = 0 := by
      intro r
      induction r with
      | zero => intro m; exact Δs_zero n t _ (fun k => by simp [Δ]) m
      | succ r ihr =>
        intro m
        have e : Δ ((r + 1) * a) f = fun k => Δ (r * a) f k + Δ a f (k + r * a) := by
          funext k; simp only [Δ]
          have : k + (r + 1) * a = k + r * a + a := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [this]; omega
        rw [e, Δs_add, ihr, Δs_shift, h0]; rfl
    exact tele n m

/-- `Π (E^a - 1)` kills the denumerant sequence. -/
theorem Δs_P : ∀ (as : List Nat), (∀ a ∈ as, 0 < a) → ∀ c m, 0 < m + c + as.sum →
    Δs 1 as (fun k => P as (k + c)) m = 0 := by
  intro as
  induction as with
  | nil => intro _ c m h; simp at h; simp [Δs, P]; omega
  | cons a t ih =>
    intro hpos c m h
    have ha : 0 < a := hpos a (by simp)
    have e : Δ (1 * a) (fun k => P (a :: t) (k + c)) = fun k => P t (k + (a + c)) := by
      funext k
      simp only [Δ, Nat.one_mul]
      have h1 : k + a + c = k + c + a := by omega
      have h2 : k + (a + c) = k + c + a := by omega
      rw [h1, h2, P_step a t ha]; omega
    simp only [Δs]; rw [e]
    apply ih (fun b hb => hpos b (by simp [hb]))
    simp at h; omega

theorem Δs_rows (as : List Nat) (hpos : ∀ a ∈ as, 0 < a) (hs : 0 < as.sum) (n j : Nat) :
    Δs n as (P as) j = 0 :=
  Δs_scale n as _ (fun m => by simpa using Δs_P as hpos 0 m (by omega)) j

/-! ## Spans of rows -/

/-- Integer combinations of `R 0, ..., R (S - 1)`. -/
inductive Sp (R : Nat → Nat → Int) (S : Nat) : (Nat → Int) → Prop
  | zero : Sp R S (fun _ => 0)
  | add (c : Int) (k : Nat) (hk : k < S) (g : Nat → Int) (hg : Sp R S g) :
      Sp R S (fun j => c * R k j + g j)

theorem Sp.plus {R S f g} (hf : Sp R S f) (hg : Sp R S g) : Sp R S (fun j => f j + g j) := by
  induction hf with
  | zero => simpa using hg
  | add c k hk f' _ ih =>
    have := Sp.add c k hk _ ih
    have e : (fun j => c * R k j + f' j + g j) = fun j => c * R k j + (f' j + g j) := by
      funext j; omega
    rw [e]; exact this

theorem Sp.row {R S} (c : Int) (k : Nat) (hk : k < S) : Sp R S (fun j => c * R k j) := by
  simpa using Sp.add c k hk _ Sp.zero

/-- `Δs n as f` is row number `as.sum` of `f` plus a combination of earlier rows. -/
theorem Δs_span (n : Nat) (as : List Nat) (hpos : ∀ a ∈ as, 0 < a) : ∀ f : Nat → Int,
    ∃ g, Sp (fun i j => f (n * i + j)) as.sum g ∧
      ∀ j, Δs n as f j = f (n * as.sum + j) + g j := by
  induction as with
  | nil => intro f; exact ⟨_, Sp.zero, fun j => by simp [Δs]⟩
  | cons a t ih =>
    intro f
    have ha : 0 < a := hpos a (by simp)
    obtain ⟨g, hg, h⟩ := ih (fun b hb => hpos b (by simp [hb])) (Δ (n * a) f)
    have hrow : ∀ i j, Δ (n * a) f (n * i + j) = f (n * (i + a) + j) - f (n * i + j) := by
      intro i j; simp only [Δ]; congr 2; rw [Nat.mul_add]; omega
    have hg' : Sp (fun i j => f (n * i + j)) (a + t.sum) g := by
      clear h
      induction hg with
      | zero => exact Sp.zero
      | add c k hk g' _ ih' =>
        have s1 := Sp.row (R := fun i j => f (n * i + j)) (S := a + t.sum) c (k + a) (by omega)
        have s2 := Sp.row (R := fun i j => f (n * i + j)) (S := a + t.sum) (-c) k (by omega)
        have := (s1.plus s2).plus ih'
        have e : (fun j => c * Δ (n * a) f (n * k + j) + g' j) =
            fun j => c * f (n * (k + a) + j) + -c * f (n * k + j) + g' j := by
          funext j; rw [hrow, Int.mul_sub, Int.neg_mul]; omega
        simp only at this ⊢
        rw [e]; exact this
    refine ⟨fun j => -1 * f (n * t.sum + j) + g j, ?_, ?_⟩
    · rw [List.sum_cons]
      exact Sp.add (-1) t.sum (by omega) g hg'
    · intro j
      simp only [Δs]
      rw [h, hrow, List.sum_cons, Nat.add_comm a t.sum]; omega

/-! ## Alternating multilinear functions of the rows -/

/-- Replace row `i` of `M` by `v`. -/
def setRow {n : Nat} (M : Fin n → Fin n → Int) (i : Fin n) (v : Fin n → Int) :
    Fin n → Fin n → Int := fun k => if k = i then v else M k

/-- Linear in each row, and zero when two rows agree. The determinant has this property. -/
structure Alternating (n : Nat) (d : (Fin n → Fin n → Int) → Int) : Prop where
  linear : ∀ M i (c : Int) u v,
    d (setRow M i (fun j => c * u j + v j)) = c * d (setRow M i u) + d (setRow M i v)
  alternating : ∀ M i k, i ≠ k → M i = M k → d M = 0

/-- The `n × n` matrix whose entries, read row by row, are `f 0, f 1, f 2, ...`. -/
def mat (n : Nat) (f : Nat → Int) : Fin n → Fin n → Int := fun i j => f (n * i.val + j.val)

theorem setRow_span {n d} (hd : Alternating n d) (f : Nat → Int) (r : Fin n) {g}
    (hg : Sp (fun i j => f (n * i + j)) r.val g) :
    d (setRow (mat n f) r (fun j => g j.val)) = 0 := by
  induction hg with
  | zero =>
    have := hd.linear (mat n f) r 1 (fun _ => 0) (fun _ => 0)
    simp only [Int.one_mul, Int.add_zero] at this
    show d (setRow (mat n f) r (fun _ => 0)) = 0
    omega
  | add c k hk g' _ ih =>
    have hkn : k < n := Nat.lt_trans hk r.isLt
    have hne : (⟨k, hkn⟩ : Fin n) ≠ r := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h0 : d (setRow (mat n f) r (fun j => f (n * k + j.val))) = 0 := by
      apply hd.alternating _ r ⟨k, hkn⟩ (Ne.symm hne)
      simp only [setRow, if_true, if_neg hne]; rfl
    rw [hd.linear (mat n f) r c (fun j => f (n * k + j.val)) (fun j => g' j.val), h0, ih]
    simp

/-- If row `r` is minus a combination of earlier rows, the matrix is singular. -/
theorem singular_of_relation {n d} (hd : Alternating n d) (f : Nat → Int) (r : Fin n) {g}
    (hg : Sp (fun i j => f (n * i + j)) r.val g)
    (h : ∀ j : Fin n, f (n * r.val + j.val) + g j.val = 0) : d (mat n f) = 0 := by
  have hz := hd.linear (mat n f) r 1 (fun _ => 0) (fun _ => 0)
  have hl := hd.linear (mat n f) r (-1) (fun j => g j.val) (fun _ => 0)
  rw [setRow_span hd f r hg] at hl
  have e : setRow (mat n f) r (fun j => -1 * g j.val + 0) = mat n f := by
    funext i j
    simp only [setRow]
    split
    · next hi => subst hi; have := h j; simp only [mat]; omega
    · rfl
  rw [e] at hl
  simp only [Int.one_mul, Int.add_zero] at hz
  rw [hl]; omega

/-- **General theorem.** For positive parts with sum `s`, the matrix is singular for all `n > s`. -/
theorem singular_of_sum_lt (as : List Nat) (hpos : ∀ a ∈ as, 0 < a) (hs : 0 < as.sum)
    {n : Nat} (hn : as.sum < n) {d} (hd : Alternating n d) : d (mat n (P as)) = 0 := by
  obtain ⟨g, hg, h⟩ := Δs_span n as hpos (P as)
  exact singular_of_relation hd (P as) ⟨as.sum, hn⟩ hg
    (fun j => by have := h j.val; rw [Δs_rows as hpos hs] at this; exact this.symm)

/-! ## The case n = 8 and the conjecture -/

theorem relation_eight : ∀ j : Fin 8,
    P [1,2,5] (8*7+j.val) + (-2 * P [1,2,5] (8*6+j.val) + (1 * P [1,2,5] (8*5+j.val)
      + (-1 * P [1,2,5] (8*2+j.val) + (2 * P [1,2,5] (8*1+j.val)
      + (-1 * P [1,2,5] (8*0+j.val) + 0))))) = 0 := by
  decide +kernel

/-- **Conjecture of Robert G. Wilson v (2006).** `a(n) = 0` for all `n > 7`. -/
theorem A119537 {n : Nat} (hn : 7 < n) {d} (hd : Alternating n d) :
    d (mat n (P [1, 2, 5])) = 0 := by
  by_cases h8 : n = 8
  · subst h8
    refine singular_of_relation hd _ ⟨7, by omega⟩
      (g := fun j => -2 * P [1,2,5] (8*6+j) + (1 * P [1,2,5] (8*5+j)
        + (-1 * P [1,2,5] (8*2+j) + (2 * P [1,2,5] (8*1+j)
        + (-1 * P [1,2,5] (8*0+j) + 0))))) ?_ relation_eight
    exact Sp.add _ 6 (by simp) _ (Sp.add _ 5 (by simp) _ (Sp.add _ 2 (by simp) _
      (Sp.add _ 1 (by simp) _ (Sp.add _ 0 (by simp) _ Sp.zero))))
  · exact singular_of_sum_lt [1, 2, 5] (by decide) (by decide) (by simp; omega) hd

end Denumerant

#print axioms Denumerant.singular_of_sum_lt
#print axioms Denumerant.A119537
