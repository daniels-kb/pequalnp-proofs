import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_11281 : (let edges : List (Nat × Nat × Nat) := [(0,3,3),(0,4,1),(0,6,3),(1,3,2),(1,4,3),(1,5,3),(1,6,3),(2,4,3),(2,7,1),(3,4,3),(3,7,3),(6,7,3)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let cs := List.range 3; let col := fun (k a b j : Nat) => if j == 0 then 0 else if j == 6 then a else if j == 7 then b else k / 3 ^ (j-1) % 3; let views := (List.range 243).map (fun k => let sizes := cs.map (fun a => (cs.filter (fun b => valid (col k a b))).length); (sizes.sum,(sizes.filter (fun s => s != 0)).length)); (List.range 10).map (fun s => (views.filter (fun w => w.1 == s)).length) = [239,2,2,0,0,0,0,0,0,0] ∧ (List.range 4).map (fun s => (views.filter (fun w => w.2 == s)).length) = [239,2,2,0]) := by
  intro edges delta valid cs col views
  have edgeConstraint (k a b u v t : ℕ) (accepted : valid (col k a b) = true)
      (edge : (u, v, t) ∈ edges) :
      delta (col k a b) u v ≠ 0 ∧ (t = 3 ∨ t = delta (col k a b) u v) := by
    change (edges.all fun e =>
      delta (col k a b) e.1 e.2.1 != 0 &&
        (e.2.2 == 3 || e.2.2 == delta (col k a b) e.1 e.2.1)) = true at accepted
    have constraint := (List.all_eq_true.mp accepted) (u, v, t) edge
    simpa only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] using constraint
  have survivingPrefix (k a b : ℕ) (inRange : k < 243)
      (accepted : valid (col k a b) = true) : k = 126 ∨ k = 207 ∨ k = 132 ∨ k = 213 := by
    have digitBound (j : ℕ) (lower : 0 < j) (upper : j ≤ 5) : col k a b j < 3 := by
      have nz : j ≠ 0 := by omega
      have n6 : j ≠ 6 := by omega
      have n7 : j ≠ 7 := by omega
      simpa [col, nz, n6, n7] using
        (Nat.mod_lt (k / 3 ^ (j - 1)) (by decide : 0 < 3))
    have c0 : col k a b 0 = 0 := rfl
    have s1 := digitBound 1 (by decide) (by decide)
    have s2 := digitBound 2 (by decide) (by decide)
    have s3 := digitBound 3 (by decide) (by decide)
    have s4 := digitBound 4 (by decide) (by decide)
    have s5 := digitBound 5 (by decide) (by decide)
    have fixedDifference (u v t : ℕ) (fixed : t ≠ 3) (edge : (u, v, t) ∈ edges) :
        (col k a b v + 3 - col k a b u) % 3 = t :=
      ((edgeConstraint k a b u v t accepted edge).2.resolve_left fixed).symm
    have d04 := fixedDifference 0 4 1 (by decide) (by simp [edges])
    have d13 := fixedDifference 1 3 2 (by decide) (by simp [edges])
    have d03 := (edgeConstraint k a b 0 3 3 accepted (by simp [edges])).1
    have d34 := (edgeConstraint k a b 3 4 3 accepted (by simp [edges])).1
    have d24 := (edgeConstraint k a b 2 4 3 accepted (by simp [edges])).1
    have d15 := (edgeConstraint k a b 1 5 3 accepted (by simp [edges])).1
    change (col k a b 3 + 3 - col k a b 0) % 3 ≠ 0 at d03
    change (col k a b 4 + 3 - col k a b 3) % 3 ≠ 0 at d34
    change (col k a b 4 + 3 - col k a b 2) % 3 ≠ 0 at d24
    change (col k a b 5 + 3 - col k a b 1) % 3 ≠ 0 at d15
    have c4 : col k a b 4 = 1 := by omega
    have c3 : col k a b 3 = 2 := by omega
    have c1 : col k a b 1 = 0 := by omega
    have c2 : col k a b 2 = 0 ∨ col k a b 2 = 2 := by omega
    have c5 : col k a b 5 = 1 ∨ col k a b 5 = 2 := by omega
    clear d04 d13 d03 d34 d24 d15
    norm_num [col] at c1 c2 c3 c4 c5
    have e1 := Nat.mod_add_div k 3
    have e2 := Nat.mod_add_div (k / 3) 3
    have e3 := Nat.mod_add_div (k / 9) 3
    have e4 := Nat.mod_add_div (k / 27) 3
    have e5 := Nat.mod_add_div (k / 81) 3
    simp only [Nat.div_div_eq_div_mul] at e2 e3 e4 e5
    norm_num at e2 e3 e4 e5
    have terminal : k / 243 = 0 := Nat.div_eq_of_lt inRange
    omega
  let view (k : ℕ) : ℕ × ℕ :=
    if k = 126 ∨ k = 207 then (1, 1)
    else if k = 132 ∨ k = 213 then (2, 2)
    else (0, 0)
  have reducedViews : views = (List.range 243).map view := by
    dsimp only [views]
    apply List.map_congr_left
    intro k member
    have inRange := List.mem_range.mp member
    by_cases survivors : k = 126 ∨ k = 207 ∨ k = 132 ∨ k = 213
    · rcases survivors with rfl | rfl | rfl | rfl <;> decide +kernel
    have first : ¬ (k = 126 ∨ k = 207) := by
      rintro (eq | eq)
      · exact survivors (Or.inl eq)
      · exact survivors (Or.inr (Or.inl eq))
    have second : ¬ (k = 132 ∨ k = 213) := by
      intro two
      exact survivors (Or.inr (Or.inr two))
    have rejected (a b : ℕ) : valid (col k a b) = false := by
      cases answer : valid (col k a b) with
      | false => rfl
      | true => exact (survivors (survivingPrefix k a b inRange answer)).elim
    simp [view, first, second, rejected, cs, List.range_succ]
  rw [reducedViews]
  decide +kernel
