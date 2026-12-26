/-!
# OEIS A119537: the n X n matrix of the first n^2 denumerants (A000115) is singular for n > 7

`D m` is the number of partitions of `m` into parts 1, 2, 5 (A000115, offset 0):
there are `r/2 + 1` partitions of `r` into parts 1 and 2; sum over the number of 5's used.
Row `i`, column `j` (from 0) of the n X n matrix is `D (n*i + j)`.
-/

def D (m : Nat) : Nat :=
  if h : m < 5 then m / 2 + 1 else D (m - 5) + (m / 2 + 1)
termination_by m

/-- First 64 terms: the 8 X 8 matrix displayed in the OEIS entry. -/
example : (List.range 16).map D = [1,1,2,2,3,4,5,6,7,8,10,11,13,14,16,18] := by
  simp [List.range, List.range.loop, D]

theorem D_step (m : Nat) : D (m + 5) = D m + ((m + 5) / 2 + 1) := by
  rw [D, dif_neg (by omega)]; simp

theorem D_ten (m : Nat) : D (m + 10) = D m + (m + 9) := by
  have h1 := D_step m
  have h2 := D_step (m + 5)
  have e : m + 5 + 5 = m + 10 := by omega
  rw [e] at h2
  omega

/-- Closed form along residues mod 10. -/
theorem D_closed (q t : Nat) : D (10 * q + t) = D t + 5 * (q * q) + (t + 4) * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 10 * (q + 1) + t = 10 * q + t + 10 := by omega
    rw [e, D_ten, ih]
    grind

theorem D_small : D 0 = 1 ∧ D 1 = 1 ∧ D 2 = 2 ∧ D 3 = 2 ∧ D 4 = 3 ∧ D 5 = 4 ∧ D 6 = 5 ∧
    D 7 = 6 ∧ D 8 = 7 ∧ D 9 = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [D]

/-- `20 * D m = (m+4)^2 + c m`, with `c` depending only on `m % 10`. -/
def cf : Nat → Int
  | 0 => 4 | 1 => -5 | 2 => 4 | 3 => -9 | 4 => -4
  | 5 => -1 | 6 => 0 | 7 => -1 | 8 => -4 | _ => -9

def c (m : Nat) : Int := cf (m % 10)

theorem D_quad_aux (q t : Nat) (ht : t < 10) :
    20 * (D (10 * q + t) : Int) =
      ((10 * q + t : Nat) + 4 : Int) * ((10 * q + t : Nat) + 4 : Int) + cf t := by
  have hc := D_closed q t
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := D_small
  rw [hc]
  match t, ht with
  | 0, _ => rw [h0]; simp only [cf]; push_cast; grind
  | 1, _ => rw [h1]; simp only [cf]; push_cast; grind
  | 2, _ => rw [h2]; simp only [cf]; push_cast; grind
  | 3, _ => rw [h3]; simp only [cf]; push_cast; grind
  | 4, _ => rw [h4]; simp only [cf]; push_cast; grind
  | 5, _ => rw [h5]; simp only [cf]; push_cast; grind
  | 6, _ => rw [h6]; simp only [cf]; push_cast; grind
  | 7, _ => rw [h7]; simp only [cf]; push_cast; grind
  | 8, _ => rw [h8]; simp only [cf]; push_cast; grind
  | 9, _ => rw [h9]; simp only [cf]; push_cast; grind

theorem D_quad (m : Nat) : 20 * (D m : Int) = ((m : Int) + 4) * ((m : Int) + 4) + c m := by
  have h := D_quad_aux (m / 10) (m % 10) (Nat.mod_lt _ (by decide))
  have hm : 10 * (m / 10) + m % 10 = m := by omega
  rw [hm] at h
  exact h

theorem c_mod (m : Nat) : c m = c (m % 10) := by
  unfold c; rw [Nat.mod_mod]

theorem c_rel_fin : ∀ n : Fin 10, ∀ j : Fin 10,
    c (8*n.val+j.val) - c (7*n.val+j.val) - c (6*n.val+j.val) + c (5*n.val+j.val)
    - c (3*n.val+j.val) + c (2*n.val+j.val) + c (n.val+j.val) - c j.val = 0 := by
  decide

theorem c_rel (n j : Nat) :
    c (8*n+j) - c (7*n+j) - c (6*n+j) + c (5*n+j)
    - c (3*n+j) + c (2*n+j) + c (n+j) - c j = 0 := by
  have h := c_rel_fin ⟨n % 10, Nat.mod_lt _ (by decide)⟩ ⟨j % 10, Nat.mod_lt _ (by decide)⟩
  simp only at h
  have e (k : Nat) : c (k*(n%10) + j%10) = c (k*n+j) := by
    rw [c_mod, c_mod (k*n+j)]
    congr 1
    simp [Nat.add_mod, Nat.mul_mod]
  have e1 : c (n%10 + j%10) = c (n+j) := by simpa using e 1
  rw [e, e, e, e, e, e, e1, ← c_mod j] at h
  exact h

/-- Every n (used for n >= 9): R8 - R7 - R6 + R5 - R3 + R2 + R1 - R0 = 0. -/
theorem row_relation (n j : Nat) :
    (D (n*8+j) : Int) - D (n*7+j) - D (n*6+j) + D (n*5+j)
    - D (n*3+j) + D (n*2+j) + D (n*1+j) - D (n*0+j) = 0 := by
  have hc := c_rel n j
  have q (k : Nat) := D_quad (n*k+j)
  have q8 := q 8; have q7 := q 7; have q6 := q 6; have q5 := q 5
  have q3 := q 3; have q2 := q 2; have q1 := q 1; have q0 := q 0
  simp only [Nat.mul_comm n, Nat.one_mul, Nat.zero_mul, Nat.zero_add] at *
  push_cast at *
  grind

/-- n = 8: R7 - 2 R6 + R5 - R2 + 2 R1 - R0 = 0. -/
theorem c_rel8 : ∀ j : Fin 8,
    c (56+j.val) - 2*c (48+j.val) + c (40+j.val) - c (16+j.val) + 2*c (8+j.val) - c j.val = 0 := by
  decide

theorem row_relation_eight (j : Fin 8) :
    (D (8*7+j.val) : Int) - 2 * D (8*6+j.val) + D (8*5+j.val)
    - D (8*2+j.val) + 2 * D (8*1+j.val) - D (8*0+j.val) = 0 := by
  have h := c_rel8 j
  have q7 := D_quad (56+j.val); have q6 := D_quad (48+j.val); have q5 := D_quad (40+j.val)
  have q2 := D_quad (16+j.val); have q1 := D_quad (8+j.val); have q0 := D_quad j.val
  simp only [Nat.reduceMul, Nat.zero_add]
  push_cast at *
  grind

#print axioms row_relation
#print axioms row_relation_eight
