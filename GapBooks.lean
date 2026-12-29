import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
open Finset BigOperators

/-! # Book Ramsey numbers R(B_{n-3}, B_n) = 4n - 5 and R(B_{n-4}, B_n) = 4n - 7

A red/blue coloring of the complete graph on `V` is a symmetric function `r : V → V → Bool`
(`true` = red); its diagonal is never used. The book `B_k` is `k` triangles sharing one edge.
A red `B_k` exists iff some red edge has at least `k` common red neighbors, and likewise for blue. -/
namespace BookDifferences

/-- Common neighbors of color `c` of `x` and `y`. -/
def pagesOf {V : Type} [Fintype V] [DecidableEq V] (c : Bool) (r : V → V → Bool) (x y : V) : ℕ :=
  (univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ r x z = c ∧ r y z = c)).card

/-- Common red neighbors of `x` and `y`: the pages of the red book on the edge `xy`. -/
abbrev redPages {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ := pagesOf true r x y

/-- Common blue neighbors of `x` and `y`. -/
abbrev bluePages {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ := pagesOf false r x y

/-- Every coloring of the complete graph on `V` has a red `B_a` or a blue `B_b`. -/
def Forces (a b : ℕ) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ r : V → V → Bool, (∀ x y, r x y = r y x) →
    ∃ x y, x ≠ y ∧ ((r x y = true ∧ a ≤ redPages r x y) ∨ (r x y = false ∧ b ≤ bluePages r x y))

/-- `R(B_a, B_b) = N`: `N` is the least number of vertices that forces one of the two books. -/
def BookRamsey (a b N : ℕ) : Prop := IsLeast {M : ℕ | Forces a b (Fin M)} N

/-! ## Monotonicity -/

/-- If a set of vertices forces a book, so does every set that contains a copy of it. -/
theorem Forces.mono {a b : ℕ} {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) (h : Forces a b V) : Forces a b W := by
  intro r hr
  obtain ⟨x, y, hxy, hb⟩ := h (fun u v => r (f u) (f v)) (fun u v => hr _ _)
  have key (c : Bool) : pagesOf c (fun u v => r (f u) (f v)) x y ≤ pagesOf c r (f x) (f y) := by
    refine card_le_card_of_injOn f ?_ f.injective.injOn
    intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨f.injective.ne hz.1, f.injective.ne hz.2.1, hz.2.2⟩
  refine ⟨f x, f y, f.injective.ne hxy, ?_⟩
  rcases hb with ⟨e, hb⟩ | ⟨e, hb⟩
  · exact Or.inl ⟨e, hb.trans (key true)⟩
  · exact Or.inr ⟨e, hb.trans (key false)⟩

/-! ## Upper bounds

The two bounds are due to Ardila (2026): `R(B_{n-3}, B_n) ≤ 4n - 5` if `n - 1` is not a square, and
`R(B_{n-4}, B_n) ≤ 4n - 7` for even `n ≠ 70`. The proofs below are written with the signed matrix `S`.
1. (`total`) The slacks of all the edges add up to `-∑ (3 d² + 2 k d)`, where `d` is red minus blue degree.
2. (in `upper3` and `upper4`) Hence every slack is zero and the coloring is regular; for `k = 4` this uses that the
   neighborhoods of a vertex have an even number of incidences (`even_pages`).
3. (`trace_sq`, `border`) A bordered matrix `H` satisfies `H² = c·I`, so its trace is a multiple of `√c`. -/
section Upper
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The signed adjacency matrix: `1` red, `-1` blue, `0` on the diagonal. -/
def s (r : V → V → Bool) (i j : V) : ℤ := if i = j then 0 else if r i j then 1 else -1

/-- Red degree minus blue degree. -/
def d (r : V → V → Bool) (i : V) : ℤ := ∑ j, s r i j

/-- The inner product of two rows of the signed matrix. -/
def G (r : V → V → Bool) (i j : V) : ℤ := ∑ k, s r i k * s r j k

omit [Fintype V] in
theorem s_symm {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i j : V) : s r i j = s r j i := by
  unfold s
  by_cases a : i = j
  · simp [a]
  simp [hr i j, a, Ne.symm a]

/-- The pages of an edge in terms of the signed matrix. -/
theorem pages (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    4 * (if r i j then (redPages r i j : ℤ) else bluePages r i j) =
    (Fintype.card V : ℤ) - 4 + s r i j * (d r i + d r j) + G r i j := by
  have H : 4 * (if r i j then (redPages r i j : ℤ) else bluePages r i j) =
      ∑ k, ((1:ℤ) - (if k = i then 2 else 0) - (if k = j then 2 else 0)
       + s r i j * (s r i k + s r j k) + s r i k * s r j k) := by
    unfold redPages bluePages pagesOf
    rw [card_filter, card_filter]
    push_cast
    cases e : r i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro k _
    all_goals
      by_cases a : k = i
      · subst k
        simp [s, h, h.symm, hr j i, e]
      by_cases b : k = j
      · subst k
        simp [s, h, h.symm, e]
      cases u : r i k <;> cases v : r j k <;> norm_num [s, h, a, b, Ne.symm a, Ne.symm b, e, u, v]
  rw [H, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← Finset.mul_sum, sum_add_distrib]
  simp [d, G]
  ring

/-- Four times the slack of the edge `ij` (zero on the diagonal), for the difference `k`. -/
def slack (k : ℤ) (r : V → V → Bool) (i j : V) : ℤ :=
  (if i = j then (Fintype.card V : ℤ) else 0) - (G r i j + s r i j * d r i + s r j i * d r j + 2 * k * s r i j + 1)

theorem slack_diag (k : ℤ) (r : V → V → Bool) (i : V) : slack k r i i = 0 := by
  have sq (j : V) : s r i j * s r i j = (1:ℤ) - (if j = i then 1 else 0) := by
    by_cases a : j = i
    · simp [a, s]
    cases b : r i j <;> simp [s, b, Ne.symm a, a]
  unfold slack G
  simp_rw [sq]
  rw [sum_sub_distrib]
  simp [s]

/-- The slack of an edge is four times the number of missing pages. -/
theorem slack_edge (k n : ℤ) (hN : (Fintype.card V : ℤ) = 4 * n - 2 * k + 1) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    slack k r i j = 4 * (if r i j then n - k - 1 - (redPages r i j : ℤ) else n - 1 - (bluePages r i j : ℤ)) := by
  have a := pages r hr i j h
  rw [hN] at a
  unfold slack
  rw [if_neg h, s_symm hr j i]
  cases e : r i j
  · have t : s r i j = -1 := by simp [s, h, e]
    simp only [e, Bool.false_eq_true, ↓reduceIte] at a ⊢
    rw [t] at a ⊢
    linarith
  · have t : s r i j = 1 := by simp [s, h, e]
    simp only [e, ↓reduceIte] at a ⊢
    rw [t] at a ⊢
    linarith

/-- Double counting: the slacks add up to `-∑ (3 d² + 2 k d)`. -/
theorem total (k : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) :
    ∑ i, ((∑ j, slack k r i j) + (3 * (d r i * d r i) + 2 * k * d r i)) = 0 := by
  have col (i : V) : ∑ j, s r j i = d r i := sum_congr rfl (fun j _ => s_symm hr j i)
  have gram : (∑ i, ∑ j, G r i j) = ∑ k, d r k * d r k := by
    calc
      _ = ∑ i, ∑ k, s r i k * d r k := by
        apply sum_congr rfl
        intro i _
        unfold G
        rw [sum_comm]
        simp_rw [← Finset.mul_sum, col]
      _ = _ := by
        rw [sum_comm]
        simp_rw [← Finset.sum_mul, col]
  have left : (∑ i, ∑ j, s r i j * d r i) = ∑ i, d r i * d r i := by
    simp_rw [← Finset.sum_mul]
    rfl
  have right : (∑ i, ∑ j, s r j i * d r j) = ∑ i, d r i * d r i := by
    rw [sum_comm]
    exact left
  have tot : (∑ i, ∑ j, s r i j) = ∑ i, d r i := rfl
  unfold slack
  simp only [sum_sub_distrib, sum_add_distrib, gram, left, right, ← Finset.mul_sum, tot, sum_ite_eq,
    mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- The degree in color `c`. -/
def deg (c : Bool) (r : V → V → Bool) (i : V) : ℕ := (univ.filter (fun j => i ≠ j ∧ r i j = c)).card

theorem deg_add (r : V → V → Bool) (i : V) : (deg true r i : ℤ) + deg false r i = Fintype.card V - 1 := by
  unfold deg
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_add_distrib]
  have e (j : V) : ((if i ≠ j ∧ r i j = true then (1:ℤ) else 0) + if i ≠ j ∧ r i j = false then 1 else 0)
      = 1 - if i = j then 1 else 0 := by
    by_cases a : i = j
    · simp [a]
    cases b : r i j <;> simp [a]
  rw [sum_congr rfl (fun j _ => e j), sum_sub_distrib]
  simp

theorem deg_sub (r : V → V → Bool) (i : V) : d r i = (deg true r i : ℤ) - deg false r i := by
  unfold deg d
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases a : i = j
  · simp [s, a]
  cases b : r i j <;> simp [s, a, b]

/-- With an odd number of vertices, red minus blue degree is even. -/
theorem d_even (r : V → V → Bool) (i : V) (m : ℤ) (hN : (Fintype.card V : ℤ) = 2 * m + 1) : ∃ t : ℤ, d r i = 2 * t := by
  refine ⟨deg true r i - m, ?_⟩
  have a := deg_add r i
  have b := deg_sub r i
  omega

omit [DecidableEq V] in
/-- A symmetric function that vanishes on the diagonal has an even sum. -/
theorem even_sum (f : V → V → ℕ) (sy : ∀ i j, f i j = f j i) (z : ∀ i, f i i = 0) : Even (∑ i, ∑ j, f i j) := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  push_cast
  rw [← Fintype.sum_prod_type' (fun i j => (f i j : ZMod 2))]
  refine sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _
    rw [sy p.2 p.1]
    exact CharTwo.add_self_eq_zero _
  · intro p _ h e
    have : p.2 = p.1 := congrArg Prod.fst e
    apply h
    rw [this, z]
    rfl
  · intro p _; exact mem_univ _
  · intro p _; rfl

/-- The pages of color `c` on the edges of color `c` at a vertex add up to an even number. -/
theorem even_pages (c : Bool) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i : V) :
    Even (∑ j, if i ≠ j ∧ r i j = c then pagesOf c r i j else 0) := by
  have e := even_sum (fun j z => if (i ≠ j ∧ r i j = c) ∧ (i ≠ z ∧ r i z = c) ∧ j ≠ z ∧ r j z = c then 1 else 0)
    (fun j z => by
      refine if_congr ?_ rfl rfl
      rw [hr j z]
      constructor <;> rintro ⟨a, b, h1, h2⟩ <;> exact ⟨b, a, h1.symm, h2⟩)
    (fun j => by simp)
  convert e using 2 with j
  split_ifs with h
  · unfold pagesOf
    rw [card_filter]
    refine sum_congr rfl fun z _ => if_congr ?_ rfl rfl
    constructor
    · rintro ⟨a, b, h1, h2⟩; exact ⟨h, ⟨a.symm, h1⟩, b.symm, h2⟩
    · rintro ⟨_, ⟨a, h1⟩, b, h2⟩; exact ⟨a.symm, b.symm, h1, h2⟩
  · symm
    exact sum_eq_zero fun z _ => if_neg fun a => h a.1

/-- If the degree and the largest allowed number of pages are odd, some page is missing at the vertex. -/
theorem missing (c : Bool) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i : V) (q : ℤ) (hq : Odd q)
    (hd : Odd (deg c r i)) (le : ∀ j, i ≠ j → r i j = c → (pagesOf c r i j : ℤ) ≤ q) :
    1 ≤ ∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0 := by
  have e : (∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0)
      = deg c r i * q - ((∑ j, if i ≠ j ∧ r i j = c then pagesOf c r i j else 0 : ℕ) : ℤ) := by
    unfold deg
    rw [card_filter]
    push_cast
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have od : Odd (∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0) := by
    rw [e]
    have a : Odd ((deg c r i : ℤ) * q) := (by exact_mod_cast hd : Odd (deg c r i : ℤ)).mul hq
    have b : Even ((∑ j, if i ≠ j ∧ r i j = c then pagesOf c r i j else 0 : ℕ) : ℤ) := by
      exact_mod_cast even_pages c r hr i
    exact a.sub_even b
  have nn : 0 ≤ ∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0 := by
    refine sum_nonneg fun j _ => ?_
    split_ifs with h
    · linarith [le j h.1 h.2]
    · exact le_rfl
  rcases od with ⟨t, ht⟩
  omega

/-- An integral matrix `H` with `H² = c·I`: the square of its trace is `c` times the square of an integer
    with the parity of the order. -/
theorem trace_sq {W : Type} [Fintype W] [DecidableEq W] (H : Matrix W W ℤ) (c : ℤ) (hc : 0 < c)
    (sq : H * H = c • (1 : Matrix W W ℤ)) : ∃ q : ℤ, H.trace ^ 2 = (2 * q - Fintype.card W) ^ 2 * c := by
  let w : ℝ := Real.sqrt c
  have cr : (0:ℝ) < c := by exact_mod_cast hc
  have w0 : w ≠ 0 := (Real.sqrt_pos.2 cr).ne'
  have ww : w * w = c := Real.mul_self_sqrt cr.le
  let R : Matrix W W ℝ := H.map (Int.castRingHom ℝ)
  have RR : R * R = (c : ℝ) • (1 : Matrix W W ℝ) := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun sq i) j)
    rw [Matrix.mul_apply] at h ⊢
    push_cast at h
    simp only [R, Matrix.map_apply, Int.coe_castRingHom]
    rw [h]
    by_cases ij : i = j <;> simp [ij]
  let P : Matrix W W ℝ := (1/2 : ℝ) • ((1 : Matrix W W ℝ) + w⁻¹ • R)
  have PP : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, RR]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← ww]
    field_simp
    ring
  have idem : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, PP]
  have pr := (LinearMap.isProj_range_iff_isIdempotentElem _).2 idem
  have tr := pr.trace
  rw [Matrix.trace_toLin'_eq] at tr
  refine ⟨Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)), ?_⟩
  set q := Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) with hq
  have t1 : P.trace = (1/2) * (Fintype.card W + w⁻¹ * R.trace) := by
    simp only [P, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, smul_eq_mul]
  have t2 : R.trace = (H.trace : ℝ) := by
    simp [R, Matrix.trace, Matrix.diag]
  rw [t1, t2] at tr
  have t3 : (H.trace : ℝ) = (2 * q - Fintype.card W) * w := by
    field_simp at tr
    linarith
  have : ((H.trace ^ 2 : ℤ) : ℝ) = (((2 * (q:ℤ) - Fintype.card W) ^ 2 * c : ℤ) : ℝ) := by
    push_cast
    rw [t3, ← ww]
    ring
  exact_mod_cast this

/-- Bordering a regular rigid coloring: `S + w·I` with a row and a column of ones and the corner `-(e + w)`. -/
theorem border (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (e w N : ℤ) (hN : (Fintype.card V : ℤ) = N)
    (reg : ∀ i, d r i = e) (rows : ∀ i j, G r i j = (if i = j then N else 0) - 1 - 2 * w * s r i j)
    (hc : (e + w) ^ 2 = w ^ 2) (c0 : 0 < N + w ^ 2) :
    ∃ q : ℤ, (N * w - (e + w)) ^ 2 = (2 * q - (N + 1)) ^ 2 * (N + w ^ 2) := by
  let H : Matrix (Option V) (Option V) ℤ := fun a b => match a, b with
    | none, none => -(e + w)
    | none, some _ => 1
    | some _, none => 1
    | some i, some j => s r i j + if i = j then w else 0
  have row (i : V) : ∑ j, s r i j = e := reg i
  have HH : H * H = (N + w ^ 2) • (1 : Matrix (Option V) (Option V) ℤ) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply]
    rcases a with _ | i <;> rcases b with _ | j
    · simp only [H, mul_one, sum_const, card_univ, nsmul_eq_mul, hN, ↓reduceIte, smul_eq_mul]
      linarith
    · simp only [H, one_mul, mul_one, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, reduceCtorEq, smul_zero]
      rw [sum_congr rfl (fun k _ => s_symm hr k j), row j]
      ring
    · simp only [H, one_mul, mul_one, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, reduceCtorEq, smul_zero]
      rw [row i]
      ring
    · have t (k : V) : (s r i k + if i = k then w else 0) * (s r k j + if k = j then w else 0)
          = s r i k * s r j k + (if i = k then w * s r k j else 0) + (if k = j then w * s r i k else 0)
            + (if i = k then (if k = j then w * w else 0) else 0) := by
        rw [s_symm hr j k]
        split_ifs <;> ring
      simp only [H, one_mul]
      rw [sum_congr rfl (fun k _ => t k)]
      simp only [sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, Option.some.injEq, smul_eq_mul]
      rw [show (∑ k, s r i k * s r j k) = G r i j from rfl, rows i j]
      split_ifs <;> ring
  obtain ⟨q, hq⟩ := trace_sq H (N + w ^ 2) c0 HH
  refine ⟨q, ?_⟩
  have tr : H.trace = N * w - (e + w) := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_option, H, s, ↓reduceIte, zero_add, sum_const, card_univ,
      nsmul_eq_mul, hN]
    ring
  rw [tr, Fintype.card_option] at hq
  push_cast at hq
  rw [hN] at hq
  exact hq

/-- If all the slacks vanish, the rows of the signed matrix are determined by the degrees. -/
theorem rows_of_slack (k : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (z : ∀ i j, slack k r i j = 0) (i j : V) :
    G r i j = (if i = j then (Fintype.card V : ℤ) else 0) - 1 - 2 * k * s r i j - s r i j * (d r i + d r j) := by
  have h := z i j
  unfold slack at h
  rw [s_symm hr j i] at h
  linarith

/-- **Upper bound, difference 3** (Ardila). -/
theorem upper3 (n : ℕ) (hV : Fintype.card V + 5 = 4 * n) (sqf : ¬ IsSquare (n - 1)) : Forces (n - 3) n V := by
  intro r hr
  by_contra! bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 2 * 3 + 1 := by omega
  have n2 : 2 ≤ n := by omega
  have nn (i j : V) : 0 ≤ slack 3 r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]
    rw [slack_edge 3 n hN r hr i j ij]
    have b := bad i j ij
    cases e : r i j
    · have := b.2 e
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := b.1 e
      simp only [↓reduceIte]; omega
  have ev (i : V) := d_even r i (2 * n - 3) (by rw [hN]; ring)
  have dd (i : V) : 0 ≤ 3 * (d r i * d r i) + 2 * 3 * d r i := by
    obtain ⟨t, ht⟩ := ev i
    rw [ht]
    rcases le_or_gt 0 t with a | a
    · positivity
    · have : t ≤ -1 := by omega
      nlinarith
  have S := (sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (sum_nonneg fun j _ => nn i j) (dd i))).1 (total 3 r hr)
  have z (i j : V) : slack 3 r i j = 0 := by
    have a := S i (mem_univ i)
    have b : ∑ j, slack 3 r i j = 0 := by linarith [dd i, sum_nonneg (s := univ) fun j _ => nn i j]
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 b j (mem_univ j)
  have two (i : V) : d r i = 0 ∨ d r i = -2 := by
    have a := S i (mem_univ i)
    have b : d r i * (d r i + 2) = 0 := by nlinarith [dd i, sum_nonneg (s := univ) fun j _ => nn i j]
    rcases mul_eq_zero.1 b with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have rows := rows_of_slack 3 r hr z
  -- the coloring is regular: `S` commutes with `S²`
  have reg (i j : V) : d r i = d r j := by
    by_contra ne
    have ij : i ≠ j := fun h => ne (by rw [h])
    have c1 : ∑ k, G r i k * s r k j = ∑ k, s r i k * G r k j := by
      simp only [G, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      rw [s_symm hr k l, s_symm hr k j]
      ring
    have e1 : ∑ k, G r i k * s r k j = (Fintype.card V : ℤ) * s r i j - d r j - 6 * G r i j - d r i * G r i j
        - ∑ k, s r i k * d r k * s r k j := by
      have t (k : V) : G r i k * s r k j = (if i = k then (Fintype.card V : ℤ) * s r k j else 0) - s r j k
          - 6 * (s r i k * s r j k) - d r i * (s r i k * s r j k) - s r i k * d r k * s r k j := by
        rw [rows i k, s_symm hr k j]; split_ifs <;> ring
      rw [sum_congr rfl fun k _ => t k]
      simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte]
      rfl
    have e2 : ∑ k, s r i k * G r k j = (Fintype.card V : ℤ) * s r i j - d r i - 6 * G r i j - d r j * G r i j
        - ∑ k, s r i k * d r k * s r k j := by
      have t (k : V) : s r i k * G r k j = (if k = j then (Fintype.card V : ℤ) * s r i k else 0) - s r i k
          - 6 * (s r i k * s r j k) - d r j * (s r i k * s r j k) - s r i k * d r k * s r k j := by
        rw [rows k j, s_symm hr k j]; split_ifs <;> ring
      rw [sum_congr rfl fun k _ => t k]
      simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte]
      rfl
    have e3 : (d r i - d r j) * (G r i j - 1) = 0 := by linarith
    have g1 : G r i j = 1 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact absurd (by linarith) ne
      · linarith
    have g2 := rows i j
    rw [if_neg ij, g1] at g2
    have sg : s r i j = 1 ∨ s r i j = -1 := by cases e : r i j <;> simp [s, ij, e]
    rcases two i with a | a <;> rcases two j with b | b <;> rcases sg with c | c <;> rw [a, b, c] at g2 <;> omega
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rcases two v with h | h
  · -- all degrees balanced: a parity contradiction
    have rg (i : V) : d r i = 0 := (reg i v).trans h
    obtain ⟨q, hq⟩ := border r hr 0 3 (4 * n - 2 * 3 + 1) hN rg
      (fun i j => by rw [rows i j, rg i, rg j, hN]; ring) (by norm_num) (by omega)
    have : (6 * (n:ℤ) - 9) ^ 2 = 4 * ((q - 2 * n + 2) ^ 2 * (n + 1)) := by linarith
    have o : Odd ((6 * (n:ℤ) - 9) ^ 2) := Odd.pow ⟨3 * n - 5, by ring⟩
    rw [this] at o
    obtain ⟨t, ht⟩ := o
    omega
  · -- the bordered matrix is a symmetric Hadamard matrix with constant diagonal
    have rg (i : V) : d r i = -2 := (reg i v).trans h
    obtain ⟨q, hq⟩ := border r hr (-2) 1 (4 * n - 2 * 3 + 1) hN rg
      (fun i j => by rw [rows i j, rg i, rg j, hN]; ring) (by norm_num) (by omega)
    have m0 : (n:ℤ) - 1 ≠ 0 := by omega
    have : ((n:ℤ) - 1) * ((n - 1) - (q - 2 * n + 2) ^ 2) = 0 := by linarith
    have k2 : (n:ℤ) - 1 = (q - 2 * n + 2) ^ 2 := by
      rcases mul_eq_zero.1 this with a | a
      · exact absurd a m0
      · linarith
    apply sqf
    refine ⟨(q - 2 * n + 2).natAbs, ?_⟩
    zify
    rw [Nat.cast_sub (by omega), abs_mul_abs_self]
    push_cast
    rw [k2]; ring

/-- **Upper bound, difference 4** (Ardila). -/
theorem upper4 (n : ℕ) (hV : Fintype.card V + 7 = 4 * n) (n5 : 5 ≤ n) (en : Even n) (n70 : n ≠ 70) :
    Forces (n - 4) n V := by
  intro r hr
  by_contra! bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 2 * 4 + 1 := by omega
  have nn (i j : V) : 0 ≤ slack 4 r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]
    rw [slack_edge 4 n hN r hr i j ij]
    have b := bad i j ij
    cases e : r i j
    · have := b.2 e
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := b.1 e
      simp only [↓reduceIte]; omega
  have ev (i : V) := d_even r i (2 * n - 4) (by rw [hN]; ring)
  -- a vertex with `d = -2` misses a red page and a blue page
  have eight (i : V) (h : d r i = -2) : 8 ≤ ∑ j, slack 4 r i j := by
    have a := deg_add r i
    have b := deg_sub r i
    rw [h] at b
    rw [hN] at a
    obtain ⟨t, ht⟩ := en
    have R := missing true r hr i (n - 4 - 1) ⟨t - 3, by omega⟩ ⟨n - 3, by omega⟩
      (fun j ij e => by have : pagesOf true r i j < n - 4 := (bad i j ij).1 e; omega)
    have B := missing false r hr i (n - 1) ⟨t - 1, by omega⟩ ⟨n - 2, by omega⟩
      (fun j ij e => by have : pagesOf false r i j < n := (bad i j ij).2 e; omega)
    have e (j : V) : slack 4 r i j = 4 * ((if i ≠ j ∧ r i j = true then (n:ℤ) - 4 - 1 - (pagesOf true r i j : ℤ) else 0)
        + if i ≠ j ∧ r i j = false then (n:ℤ) - 1 - (pagesOf false r i j : ℤ) else 0) := by
      by_cases ij : i = j
      · subst j; rw [slack_diag]; simp
      rw [slack_edge 4 n hN r hr i j ij]
      cases c : r i j <;> simp [ij]
    rw [sum_congr rfl fun j _ => e j, ← mul_sum, sum_add_distrib]
    linarith
  have g (i : V) : 0 ≤ (∑ j, slack 4 r i j) + (3 * (d r i * d r i) + 2 * 4 * d r i) ∧
      ((∑ j, slack 4 r i j) + (3 * (d r i * d r i) + 2 * 4 * d r i) = 0 → d r i = 0) := by
    have row := sum_nonneg (s := univ) fun j _ => nn i j
    obtain ⟨t, ht⟩ := ev i
    by_cases t1 : t = -1
    · have h : d r i = -2 := by rw [ht, t1]; norm_num
      have := eight i h
      rw [h]
      constructor
      · linarith
      · intro; linarith
    · rw [ht]
      have p : 0 ≤ t * (3 * t + 4) := by
        rcases le_or_gt 0 t with a | a
        · positivity
        · have : t ≤ -2 := by omega
          nlinarith
      refine ⟨by nlinarith, fun h => ?_⟩
      have : t * (3 * t + 4) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with a | a
      · rw [a]; norm_num
      · omega
  have S := (sum_eq_zero_iff_of_nonneg (fun i _ => (g i).1)).1 (total 4 r hr)
  have rg (i : V) : d r i = 0 := (g i).2 (S i (mem_univ i))
  have z (i j : V) : slack 4 r i j = 0 := by
    have a := S i (mem_univ i)
    rw [rg i] at a
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 (by linarith) j (mem_univ j)
  have rows := rows_of_slack 4 r hr z
  obtain ⟨q, hq⟩ := border r hr 0 4 (4 * n - 2 * 4 + 1) hN rg
    (fun i j => by rw [rows i j, rg i, rg j, hN]; ring) (by norm_num) (by omega)
  -- `4n + 9` divides `4 · 289`, so it is 289
  have k1 : 64 * ((n:ℤ) - 2) ^ 2 = (q - 2 * n + 3) ^ 2 * (4 * n + 9) := by linarith
  have k2 : (4 * (n:ℤ) + 9) ∣ 4 * 289 :=
    ⟨(q - 2 * n + 3) ^ 2 - 4 * (4 * n - 25), by linear_combination k1⟩
  have k3 : (4 * n + 9) ∣ 4 * 289 := by exact_mod_cast k2
  have k4 : (4 * n + 9) ∣ 289 := by
    refine Nat.Coprime.dvd_of_dvd_mul_left ?_ k3
    rw [show 4 * n + 9 = 1 + 4 * (n + 2) by ring]
    simp
  have k5 : 4 * n + 9 ∈ Nat.divisors (17 ^ 2) := Nat.mem_divisors.2 ⟨by simpa using k4, by norm_num⟩
  rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 17)] at k5
  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at k5
  obtain ⟨x, hx, k6⟩ := k5
  interval_cases x <;> omega
end Upper

/-! ## Lower bound: two circulant blocks

Vertices are pairs (residue modulo `m`, block). The sets `A` and `B` are given as binary numbers.
The two blocks are complementary, as in the work of Ardila.
Block 1 (`false`): red iff the difference is in `A`. Block 2 (`true`): the complement of `A`.
Cross edges: red iff (residue in block 2) - (residue in block 1) is in `B`. -/
section Lower
variable {m : ℕ} [NeZero m]

/-- Membership of a residue in a set written in binary. -/
def bit (A : ℕ) (x : ZMod m) : Bool := Nat.testBit A x.val

def red (A B : ℕ) (p q : ZMod m × Bool) : Bool :=
  match p.2, q.2 with
  | false, false => bit A (q.1 - p.1)
  | false, true  => bit B (q.1 - p.1)
  | true,  false => bit B (p.1 - q.1)
  | true,  true  => decide (q.1 ≠ p.1) && !bit A (q.1 - p.1)

theorem pagesOf_equiv {V : Type} [Fintype V] [DecidableEq V] (c : Bool) (r : V → V → Bool) (σ : V ≃ V)
    (h : ∀ x y, r (σ x) (σ y) = r x y) (x y : V) : pagesOf c r (σ x) (σ y) = pagesOf c r x y := by
  unfold pagesOf
  refine (card_equiv σ fun z => ?_).symm
  simp [h, σ.injective.eq_iff]

/-- Translation of both blocks. -/
def shift (k : ZMod m) : (ZMod m × Bool) ≃ (ZMod m × Bool) :=
  (Equiv.addRight k).prodCongr (Equiv.refl Bool)

omit [NeZero m] in
theorem red_shift (A B : ℕ) (k : ZMod m) (p q : ZMod m × Bool) :
    red A B (shift k p) (shift k q) = red A B p q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  cases b <;> cases e <;> simp [red, shift]

omit [NeZero m] in
theorem red_symm (A B : ℕ) (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (p q : ZMod m × Bool) :
    red A B p q = red A B q p := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  have h : bit A (c - a) = bit A (a - c) := by rw [← neg_sub, hA]
  by_cases hca : c = a
  · subst hca; cases b <;> cases e <;> simp [red]
  · have hac : ¬ a = c := fun h => hca h.symm
    cases b <;> cases e <;> simp [red, h, hca, hac]

/-- The finite check: the edges at the two base vertices `(0, b)`. -/
abbrev Good (m : ℕ) [NeZero m] (A B a n : ℕ) (b : Bool) (q : ZMod m × Bool) : Prop :=
  q ≠ (0, b) → (red A B (0, b) q = true → redPages (red A B) (0, b) q < a) ∧
    (red A B (0, b) q = false → bluePages (red A B) (0, b) q < n)

/-- **Lower bound.** By translation, the check at the base vertices covers every edge. -/
theorem lower (m A B a n : ℕ) [NeZero m] (hA : ∀ x : ZMod m, bit A (-x) = bit A x)
    (base : ∀ b q, Good m A B a n b q) : ¬ Forces a n (ZMod m × Bool) := by
  intro h
  obtain ⟨p, q, hpq, hb⟩ := h (red A B) (red_symm A B hA)
  have hp : shift (-p.1) p = (0, p.2) := by
    obtain ⟨a, b⟩ := p; simp [shift]
  have hq : shift (-p.1) q ≠ (0, p.2) := by
    rw [← hp]; exact fun h => hpq ((shift (-p.1)).injective h).symm
  have b := base p.2 (shift (-p.1) q) hq
  rw [← hp, redPages, bluePages, pagesOf_equiv _ _ _ (red_shift A B (-p.1)),
    pagesOf_equiv _ _ _ (red_shift A B (-p.1)), red_shift] at b
  rcases hb with ⟨e, hb⟩ | ⟨e, hb⟩
  · exact absurd (b.1 e) (not_lt.2 hb)
  · exact absurd (b.2 e) (not_lt.2 hb)
/-! ### A fast version of the finite check

The same counts done with binary numbers: a neighborhood is a number, a translation is a rotation of its
digits, and the pages of an edge are the ones of a bitwise "and". `good_of_check` proves that this version
implies the original one. -/

/-- How many of the `k` lowest binary digits of `W` are ones. -/
def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, W => W % 2 + pop k (W / 2)

theorem pop_eq (k W : ℕ) : pop k W = ∑ z ∈ range k, if Nat.testBit W z = true then 1 else 0 := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ', pop, ih, add_comm]
    congr 1
    · exact sum_congr rfl fun z _ => by rw [Nat.testBit_succ]
    · rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one W with h | h <;> simp [h]

/-- The lowest `m` digits of the result are the cyclic rotation by `x` places of the `m` digits of `W`
    (`rot_bit`). Higher digits may remain and are never read. -/
def rot (m W x : ℕ) : ℕ := (W ||| (W <<< m)) >>> (m - x)

theorem rot_bit {m W x z : ℕ} (hW : W < 2 ^ m) (hx : x < m) (hz : z < m) :
    Nat.testBit (rot m W x) z = Nat.testBit W ((z + (m - x)) % m) := by
  rw [rot, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, add_comm (m - x) z]
  rcases lt_or_ge (z + (m - x)) m with h | h
  · rw [Nat.mod_eq_of_lt h]; simp [not_le.2 h]
  · have e : (z + (m - x)) % m = z + (m - x) - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have w : Nat.testBit W (z + (m - x)) = false :=
      Nat.testBit_lt_two_pow (hW.trans_le (Nat.pow_le_pow_right (by norm_num) h))
    rw [e, w]; simp [h]

/-- The residues `y` such that `(y, f)` is a neighbor of color `c` of `(0, e)` (`true` = red).
    `C` is the set of the opposites of `B`. -/
def nb (m A B C : ℕ) : Bool → Bool → Bool → ℕ
  | true,  false, false => A
  | true,  false, true  => B
  | true,  true,  false => C
  | true,  true,  true  => (2 ^ m - 1) ^^^ (A ||| 1)
  | false, false, false => (2 ^ m - 1) ^^^ (A ||| 1)
  | false, false, true  => (2 ^ m - 1) ^^^ B
  | false, true,  false => (2 ^ m - 1) ^^^ C
  | false, true,  true  => A

/-- The eight numbers of `nb` are what they should be. -/
abbrev NbOk (m : ℕ) [NeZero m] (A B C : ℕ) : Prop := ∀ c e f, nb m A B C c e f < 2 ^ m ∧
  ∀ y : ZMod m, Nat.testBit (nb m A B C c e f) y.val = decide ((y, f) ≠ ((0 : ZMod m), e) ∧ red A B (0, e) (y, f) = c)

/-- Common neighbors of color `c` of `(0, b)` and `(x, e)`. -/
def common (m A B C : ℕ) (c b e : Bool) (x : ℕ) : ℕ :=
  pop m (nb m A B C c b false &&& rot m (nb m A B C c e false) x) +
  pop m (nb m A B C c b true &&& rot m (nb m A B C c e true) x)

theorem common_eq (A B C : ℕ) (hN : NbOk m A B C) (c b e : Bool) (x : ZMod m) :
    (univ.filter (fun z : ZMod m × Bool => z ≠ (0, b) ∧ z ≠ (x, e) ∧ red A B (0, b) z = c ∧ red A B (x, e) z = c)).card
      = common m A B C c b e x.val := by
  have key (f : Bool) (z : ZMod m) :
      ((z, f) ≠ ((0 : ZMod m), b) ∧ (z, f) ≠ (x, e) ∧ red A B (0, b) (z, f) = c ∧ red A B (x, e) (z, f) = c) ↔
      Nat.testBit (nb m A B C c b f &&& rot m (nb m A B C c e f) x.val) z.val = true := by
    have s : (z - x).val = (z.val + (m - x.val)) % m := by
      rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zero_sub, sub_eq_add_neg]
    have t := red_shift A B (-x) (x, e) (z, f)
    have e1 : shift (-x) (x, e) = (0, e) := by simp [shift]
    have e2 : shift (-x) (z, f) = (z - x, f) := by simp [shift, sub_eq_add_neg]
    rw [e1, e2] at t
    have u : ((z - x, f) ≠ ((0 : ZMod m), e)) ↔ ((z, f) ≠ (x, e)) := by simp [sub_eq_zero]
    rw [Nat.testBit_and, rot_bit (hN c e f).1 (ZMod.val_lt x) (ZMod.val_lt z), ← s, (hN c b f).2, (hN c e f).2, t]
    simp only [Bool.and_eq_true, decide_eq_true_eq, u]
    tauto
  have r (f : Bool) : (∑ z : ZMod m, if ((z, f) ≠ ((0 : ZMod m), b) ∧ (z, f) ≠ (x, e) ∧
      red A B (0, b) (z, f) = c ∧ red A B (x, e) (z, f) = c) then 1 else 0)
      = pop m (nb m A B C c b f &&& rot m (nb m A B C c e f) x.val) := by
    rw [pop_eq]
    refine sum_bij' (fun z _ => z.val) (fun z _ => (z : ZMod m)) (fun z _ => mem_range.2 (ZMod.val_lt z))
      (fun _ _ => mem_univ _) (fun z _ => ZMod.natCast_zmod_val z)
      (fun z hz => ZMod.val_cast_of_lt (mem_range.1 hz)) (fun z _ => ?_)
    simp only [key f z]
  rw [card_filter, Fintype.sum_prod_type_right, Fintype.sum_bool, r, r, common, add_comm]

/-- Do all `k < m` satisfy `f`? -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

theorem allBelow_spec (f : ℕ → Bool) (m : ℕ) (h : allBelow f m = true) : ∀ k < m, f k = true := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with a | a
    · exact ih h.2 k a
    · rw [a]; exact h.1

/-- The edge from `(0, b)` to `(x, e)` is not the spine of a forbidden book. -/
def edgeOk (m A B C a n : ℕ) (b e : Bool) (x : ℕ) : Bool :=
  (Nat.beq x 0 && e == b) || bif Nat.testBit (nb m A B C true b e) x then Nat.blt (common m A B C true b e x) a
    else Nat.blt (common m A B C false b e x) n

def check (m A B C a n : ℕ) : Bool :=
  (allBelow (edgeOk m A B C a n false false) m && allBelow (edgeOk m A B C a n false true) m) &&
  (allBelow (edgeOk m A B C a n true false) m && allBelow (edgeOk m A B C a n true true) m)

theorem good_of_check (A B C a₀ n : ℕ) (hN : NbOk m A B C) (h : check m A B C a₀ n = true) :
    ∀ b q, Good m A B a₀ n b q := by
  intro b ⟨x, e⟩ hq
  have g : edgeOk m A B C a₀ n b e x.val = true := by
    simp only [check, Bool.and_eq_true] at h
    cases b <;> cases e
    · exact allBelow_spec _ m h.1.1 _ (ZMod.val_lt x)
    · exact allBelow_spec _ m h.1.2 _ (ZMod.val_lt x)
    · exact allBelow_spec _ m h.2.1 _ (ZMod.val_lt x)
    · exact allBelow_spec _ m h.2.2 _ (ZMod.val_lt x)
  have nz : (Nat.beq x.val 0 && e == b) = false := by
    rw [Bool.eq_false_iff]
    intro a
    rw [Bool.and_eq_true, beq_iff_eq] at a
    exact hq (Prod.ext ((ZMod.val_eq_zero x).1 (Nat.eq_of_beq_eq_true a.1)) a.2)
  have a : Nat.testBit (nb m A B C true b e) x.val = red A B (0, b) (x, e) := by
    rw [(hN true b e).2 x]
    cases r : red A B (0, b) (x, e) <;> simp [hq]
  rw [edgeOk, nz, Bool.false_or, a] at g
  constructor
  · intro r
    rw [r, cond_true] at g
    have := Nat.le_of_ble_eq_true g
    rw [← common_eq A B C hN] at this
    exact this
  · intro r
    rw [r, cond_false] at g
    have := Nat.le_of_ble_eq_true g
    rw [← common_eq A B C hN] at this
    exact this
end Lower

/-- The two-block coloring rules out every smaller number of vertices. -/
theorem least (m A B C a n N : ℕ) [NeZero m] (hN : N = 2 * m + 1) (hA : ∀ x : ZMod m, bit A (-x) = bit A x)
    (nb : NbOk m A B C) (hc : check m A B C a n = true) (M : ℕ) (hM : Forces a n (Fin M)) : N ≤ M := by
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card (ZMod m × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, Fintype.card_bool]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact lower m A B a n hA (good_of_check A B C a n nb hc) (Forces.mono f hM)

/-- Difference 3: `4n - 5` is the least number of vertices that forces one of the books. -/
theorem exact3 (m A B C n : ℕ) [NeZero m] (hm : m + 3 = 2 * n) (sqf : ¬ IsSquare (n - 1))
    (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (nb : NbOk m A B C) (hc : check m A B C (n - 3) n = true) :
    BookRamsey (n - 3) n (4 * n - 5) := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact ⟨upper3 n (by rw [Fintype.card_fin]; omega) sqf, least m A B C (n - 3) n _ (by omega) hA nb hc⟩

/-- Difference 4: `4n - 7` is the least number of vertices that forces one of the books. -/
theorem exact4 (m A B C n : ℕ) [NeZero m] (hm : m + 4 = 2 * n) (n5 : 5 ≤ n) (en : Even n) (n70 : n ≠ 70)
    (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (nb : NbOk m A B C) (hc : check m A B C (n - 4) n = true) :
    BookRamsey (n - 4) n (4 * n - 7) := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact ⟨upper4 n (by rw [Fintype.card_fin]; omega) n5 en n70, least m A B C (n - 4) n _ (by omega) hA nb hc⟩

/-- A list of residues as a binary number: bit `x` is set iff `x` is in the list. -/
def ofList (l : List ℕ) : ℕ := l.foldl (fun t x => t ||| (1 <<< x)) 0


/-! ### `R(B_22, B_25) = 95`, modulus 47 -/
namespace D3N25
def listA : List ℕ := [1, 3, 6, 9, 10, 13, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 34, 37, 38, 41, 44, 46]
def listB : List ℕ := [0, 1, 4, 6, 12, 13, 14, 16, 17, 18, 19, 22, 23, 25, 27, 28, 30, 34, 38, 39, 45, 46]
def A : ℕ := 90590485947978
def B : ℕ := 106396453400659
/-- the opposites of `B` -/
def C : ℕ := 81428072768263
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 22 ∧ listB.length = 22 := by decide +kernel
theorem symm : ∀ x : ZMod 47, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 47 A B C := by decide +kernel
theorem checked : check 47 A B C 22 25 = true := by decide +kernel
end D3N25
theorem ramsey_B22_B25_eq_95 : BookRamsey 22 25 95 :=
  exact3 47 D3N25.A D3N25.B D3N25.C 25 (by norm_num) (by decide +kernel) D3N25.symm D3N25.neighbors D3N25.checked

/-! ### `R(B_28, B_31) = 119`, modulus 59 -/
namespace D3N31
def listA : List ℕ := [2, 4, 6, 13, 14, 15, 16, 17, 19, 20, 21, 24, 26, 29, 30, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 53, 55, 57]
def listB : List ℕ := [1, 2, 3, 5, 8, 9, 11, 13, 14, 15, 18, 19, 22, 26, 29, 34, 38, 39, 40, 41, 43, 46, 48, 49, 54, 55, 56, 57]
def A : ℕ := 189289492584849492
def B : ℕ := 271143708367055662
/-- the opposites of `B` -/
def C : ℕ := 526203322449603644
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 28 ∧ listB.length = 28 := by decide +kernel
theorem symm : ∀ x : ZMod 59, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 59 A B C := by decide +kernel
theorem checked : check 59 A B C 28 31 = true := by decide +kernel
end D3N31
theorem ramsey_B28_B31_eq_119 : BookRamsey 28 31 119 :=
  exact3 59 D3N31.A D3N31.B D3N31.C 31 (by norm_num) (by decide +kernel) D3N31.symm D3N31.neighbors D3N31.checked

/-! ### `R(B_29, B_32) = 123`, modulus 61 -/
namespace D3N32
def listA : List ℕ := [5, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 25, 26, 28, 30, 31, 33, 35, 36, 41, 42, 43, 44, 47, 48, 50, 51, 52, 54, 56]
def listB : List ℕ := [0, 1, 3, 4, 5, 8, 12, 13, 16, 18, 21, 28, 30, 32, 33, 34, 40, 41, 43, 44, 45, 47, 48, 50, 51, 53, 54, 55, 60]
def A : ℕ := 98408604970675872
def B : ℕ := 1219836714171052347
/-- the opposites of `B` -/
def C : ℕ := 1667221378714529219
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 30 ∧ listB.length = 29 := by decide +kernel
theorem symm : ∀ x : ZMod 61, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 61 A B C := by decide +kernel
theorem checked : check 61 A B C 29 32 = true := by decide +kernel
end D3N32
theorem ramsey_B29_B32_eq_123 : BookRamsey 29 32 123 :=
  exact3 61 D3N32.A D3N32.B D3N32.C 32 (by norm_num) (by decide +kernel) D3N32.symm D3N32.neighbors D3N32.checked

/-! ### `R(B_31, B_34) = 131`, modulus 65 -/
namespace D3N34
def listA : List ℕ := [1, 2, 3, 4, 8, 9, 10, 12, 14, 16, 17, 25, 26, 29, 30, 32, 33, 35, 36, 39, 40, 48, 49, 51, 53, 55, 56, 57, 61, 62, 63, 64]
def listB : List ℕ := [1, 4, 5, 7, 8, 12, 13, 15, 16, 17, 18, 22, 26, 27, 28, 33, 35, 37, 39, 40, 42, 45, 47, 49, 52, 55, 58, 61, 62, 63, 64]
def A : ℕ := 34851951908279768862
def B : ℕ := 34917153010994360754
/-- the opposites of `B` -/
def C : ℕ := 22353485776878380190
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 32 ∧ listB.length = 31 := by decide +kernel
theorem symm : ∀ x : ZMod 65, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 65 A B C := by decide +kernel
theorem checked : check 65 A B C 31 34 = true := by decide +kernel
end D3N34
theorem ramsey_B31_B34_eq_131 : BookRamsey 31 34 131 :=
  exact3 65 D3N34.A D3N34.B D3N34.C 34 (by norm_num) (by decide +kernel) D3N34.symm D3N34.neighbors D3N34.checked

/-! ### `R(B_32, B_35) = 135`, modulus 67 -/
namespace D3N35
def listA : List ℕ := [2, 3, 4, 12, 15, 16, 18, 20, 21, 22, 23, 24, 26, 29, 31, 33, 34, 36, 38, 41, 43, 44, 45, 46, 47, 49, 51, 52, 55, 63, 64, 65]
def listB : List ℕ := [6, 8, 9, 10, 11, 14, 15, 19, 20, 21, 23, 26, 27, 30, 31, 35, 37, 39, 41, 42, 44, 45, 48, 49, 50, 51, 52, 54, 58, 61, 64, 65]
def A : ℕ := 64607226654455336988
def B : ℕ := 57961105827898642240
/-- the opposites of `B` -/
def C : ℕ := 3400731402504741452
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 32 ∧ listB.length = 32 := by decide +kernel
theorem symm : ∀ x : ZMod 67, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 67 A B C := by decide +kernel
theorem checked : check 67 A B C 32 35 = true := by decide +kernel
end D3N35
theorem ramsey_B32_B35_eq_135 : BookRamsey 32 35 135 :=
  exact3 67 D3N35.A D3N35.B D3N35.C 35 (by norm_num) (by decide +kernel) D3N35.symm D3N35.neighbors D3N35.checked

/-! ### `R(B_33, B_36) = 139`, modulus 69 -/
namespace D3N36
def listA : List ℕ := [3, 4, 6, 7, 10, 12, 13, 15, 16, 17, 18, 20, 25, 27, 31, 32, 33, 36, 37, 38, 42, 44, 49, 51, 52, 53, 54, 56, 57, 59, 62, 63, 65, 66]
def listB : List ℕ := [4, 6, 7, 10, 11, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 34, 41, 43, 44, 45, 46, 50, 53, 57, 58, 59, 61, 67, 68]
def A : ℕ := 125342518465585984728
def B : ℕ := 446046774357833256144
/-- the opposites of `B` -/
def C : ℕ := 51628065083915574534
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 34 ∧ listB.length = 33 := by decide +kernel
theorem symm : ∀ x : ZMod 69, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 69 A B C := by decide +kernel
theorem checked : check 69 A B C 33 36 = true := by decide +kernel
end D3N36
theorem ramsey_B33_B36_eq_139 : BookRamsey 33 36 139 :=
  exact3 69 D3N36.A D3N36.B D3N36.C 36 (by norm_num) (by decide +kernel) D3N36.symm D3N36.neighbors D3N36.checked

/-! ### `R(B_35, B_38) = 147`, modulus 73 -/
namespace D3N38
def listA : List ℕ := [1, 3, 4, 6, 8, 16, 17, 20, 21, 23, 26, 27, 28, 29, 31, 34, 35, 36, 37, 38, 39, 42, 44, 45, 46, 47, 50, 52, 53, 56, 57, 65, 67, 69, 70, 72]
def listB : List ℕ := [1, 2, 7, 8, 11, 14, 15, 20, 22, 23, 24, 25, 26, 28, 29, 30, 32, 34, 36, 38, 39, 42, 47, 48, 49, 50, 51, 54, 58, 63, 64, 65, 67, 69, 70]
def A : ℕ := 6677952433530095206746
def B : ℕ := 1983335600875461724550
/-- the opposites of `B` -/
def C : ℕ := 7199720000467688261464
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 36 ∧ listB.length = 35 := by decide +kernel
theorem symm : ∀ x : ZMod 73, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 73 A B C := by decide +kernel
theorem checked : check 73 A B C 35 38 = true := by decide +kernel
end D3N38
theorem ramsey_B35_B38_eq_147 : BookRamsey 35 38 147 :=
  exact3 73 D3N38.A D3N38.B D3N38.C 38 (by norm_num) (by decide +kernel) D3N38.symm D3N38.neighbors D3N38.checked

/-! ### `R(B_36, B_39) = 151`, modulus 75 -/
namespace D3N39
def listA : List ℕ := [5, 6, 7, 9, 11, 12, 14, 15, 19, 20, 21, 22, 24, 28, 31, 32, 33, 36, 39, 42, 43, 44, 47, 51, 53, 54, 55, 56, 60, 61, 63, 64, 66, 68, 69, 70]
def listB : List ℕ := [0, 5, 7, 10, 12, 13, 14, 18, 19, 20, 23, 24, 25, 27, 28, 31, 32, 33, 34, 35, 36, 38, 42, 44, 48, 50, 51, 53, 54, 55, 56, 59, 64, 66, 70, 73]
def A : ℕ := 2171088725120942398176
def B : ℕ := 10718273557141936436385
/-- the opposites of `B` -/
def C : ℕ := 1529034454982609930789
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 36 ∧ listB.length = 36 := by decide +kernel
theorem symm : ∀ x : ZMod 75, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 75 A B C := by decide +kernel
theorem checked : check 75 A B C 36 39 = true := by decide +kernel
end D3N39
theorem ramsey_B36_B39_eq_151 : BookRamsey 36 39 151 :=
  exact3 75 D3N39.A D3N39.B D3N39.C 39 (by norm_num) (by decide +kernel) D3N39.symm D3N39.neighbors D3N39.checked

/-! ### `R(B_37, B_40) = 155`, modulus 77 -/
namespace D3N40
def listA : List ℕ := [2, 3, 5, 7, 8, 12, 14, 18, 20, 21, 26, 27, 28, 29, 30, 31, 32, 34, 38, 39, 43, 45, 46, 47, 48, 49, 50, 51, 56, 57, 59, 63, 65, 69, 70, 72, 74, 75]
def listB : List ℕ := [0, 1, 4, 7, 8, 11, 12, 13, 15, 16, 20, 22, 23, 24, 25, 28, 30, 31, 34, 36, 37, 39, 40, 44, 45, 50, 58, 60, 62, 67, 68, 70, 71, 72, 73, 74, 75]
def A : ℕ := 63208565680161883967916
def B : ℕ := 74826047981417751755155
/-- the opposites of `B` -/
def C : ℕ := 86909741316031975687933
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 38 ∧ listB.length = 37 := by decide +kernel
theorem symm : ∀ x : ZMod 77, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 77 A B C := by decide +kernel
theorem checked : check 77 A B C 37 40 = true := by decide +kernel
end D3N40
theorem ramsey_B37_B40_eq_155 : BookRamsey 37 40 155 :=
  exact3 77 D3N40.A D3N40.B D3N40.C 40 (by norm_num) (by decide +kernel) D3N40.symm D3N40.neighbors D3N40.checked

/-! ### `R(B_38, B_41) = 159`, modulus 79 -/
namespace D3N41
def listA : List ℕ := [6, 8, 9, 11, 12, 14, 15, 18, 20, 22, 24, 25, 29, 30, 33, 34, 35, 36, 37, 42, 43, 44, 45, 46, 49, 50, 54, 55, 57, 59, 61, 64, 65, 67, 68, 70, 71, 73]
def listB : List ℕ := [2, 3, 4, 5, 6, 8, 9, 13, 15, 16, 20, 21, 23, 30, 32, 34, 35, 38, 40, 43, 45, 46, 47, 48, 49, 53, 54, 55, 56, 59, 63, 65, 67, 68, 69, 72, 76, 77]
def A : ℕ := 13487652205484060236608
def B : ℕ := 232475804858608686048124
/-- the opposites of `B` -/
def C : ℕ := 296430891400513044176012
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 38 ∧ listB.length = 38 := by decide +kernel
theorem symm : ∀ x : ZMod 79, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 79 A B C := by decide +kernel
theorem checked : check 79 A B C 38 41 = true := by decide +kernel
end D3N41
theorem ramsey_B38_B41_eq_159 : BookRamsey 38 41 159 :=
  exact3 79 D3N41.A D3N41.B D3N41.C 41 (by norm_num) (by decide +kernel) D3N41.symm D3N41.neighbors D3N41.checked

/-! ### `R(B_40, B_43) = 167`, modulus 83 -/
namespace D3N43
def listA : List ℕ := [3, 4, 6, 7, 8, 10, 13, 15, 19, 23, 25, 28, 31, 32, 33, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47, 50, 51, 52, 55, 58, 60, 64, 68, 70, 73, 75, 76, 77, 79, 80]
def listB : List ℕ := [4, 6, 7, 9, 11, 12, 13, 14, 20, 21, 22, 23, 26, 27, 31, 35, 37, 38, 40, 41, 43, 44, 45, 46, 48, 49, 50, 54, 56, 57, 59, 64, 65, 66, 68, 69, 70, 72, 76, 80]
def A : ℕ := 2088781657035155314353624
def B : ℕ := 1291402025122131315030736
/-- the opposites of `B` -/
def C : ℕ := 858897918973212269406344
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 40 ∧ listB.length = 40 := by decide +kernel
theorem symm : ∀ x : ZMod 83, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 83 A B C := by decide +kernel
theorem checked : check 83 A B C 40 43 = true := by decide +kernel
end D3N43
theorem ramsey_B40_B43_eq_167 : BookRamsey 40 43 167 :=
  exact3 83 D3N43.A D3N43.B D3N43.C 43 (by norm_num) (by decide +kernel) D3N43.symm D3N43.neighbors D3N43.checked

/-! ### `R(B_41, B_44) = 171`, modulus 85 -/
namespace D3N44
def listA : List ℕ := [2, 6, 8, 10, 11, 13, 14, 15, 18, 24, 25, 29, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 52, 53, 54, 56, 60, 61, 67, 70, 71, 72, 74, 75, 77, 79, 83]
def listB : List ℕ := [0, 2, 5, 8, 10, 14, 17, 20, 21, 29, 30, 31, 32, 34, 35, 37, 39, 40, 43, 45, 46, 50, 51, 54, 55, 56, 57, 58, 62, 63, 65, 68, 69, 71, 73, 75, 78, 80, 81, 82, 84]
def A : ℕ := 10492068872148561892273476
def B : ℕ := 28158046888312249372525861
/-- the opposites of `B` -/
def C : ℕ := 11071938846104103347770555
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 42 ∧ listB.length = 41 := by decide +kernel
theorem symm : ∀ x : ZMod 85, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 85 A B C := by decide +kernel
theorem checked : check 85 A B C 41 44 = true := by decide +kernel
end D3N44
theorem ramsey_B41_B44_eq_171 : BookRamsey 41 44 171 :=
  exact3 85 D3N44.A D3N44.B D3N44.C 44 (by norm_num) (by decide +kernel) D3N44.symm D3N44.neighbors D3N44.checked

/-! ### `R(B_42, B_45) = 175`, modulus 87 -/
namespace D3N45
def listA : List ℕ := [1, 3, 6, 7, 8, 10, 11, 17, 18, 19, 20, 23, 24, 25, 29, 32, 35, 39, 40, 42, 43, 44, 45, 47, 48, 52, 55, 58, 62, 63, 64, 67, 68, 69, 70, 76, 77, 79, 80, 81, 84, 86]
def listB : List ℕ := [0, 1, 7, 9, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 28, 30, 32, 33, 34, 40, 43, 44, 45, 46, 48, 49, 52, 53, 54, 55, 56, 57, 60, 63, 64, 67, 69, 74, 77, 83, 85]
def A : ℕ := 101174225749342897676619210
def B : ℕ := 48527804955473311652373123
/-- the opposites of `B` -/
def C : ℕ := 78919808981421940991599637
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 42 ∧ listB.length = 42 := by decide +kernel
theorem symm : ∀ x : ZMod 87, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 87 A B C := by decide +kernel
theorem checked : check 87 A B C 42 45 = true := by decide +kernel
end D3N45
theorem ramsey_B42_B45_eq_175 : BookRamsey 42 45 175 :=
  exact3 87 D3N45.A D3N45.B D3N45.C 45 (by norm_num) (by decide +kernel) D3N45.symm D3N45.neighbors D3N45.checked

/-! ### `R(B_14, B_18) = 65`, modulus 32 -/
namespace D4N18
def listA : List ℕ := [2, 4, 9, 10, 11, 13, 14, 16, 18, 19, 21, 22, 23, 28, 30]
def listB : List ℕ := [2, 3, 4, 7, 9, 10, 12, 13, 17, 20, 23, 24, 25, 26]
def A : ℕ := 1357737492
def B : ℕ := 127022748
/-- the opposites of `B` -/
def C : ℕ := 1926796224
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 15 ∧ listB.length = 14 := by decide +kernel
theorem symm : ∀ x : ZMod 32, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 32 A B C := by decide +kernel
theorem checked : check 32 A B C 14 18 = true := by decide +kernel
end D4N18
theorem ramsey_B14_B18_eq_65 : BookRamsey 14 18 65 :=
  exact4 32 D4N18.A D4N18.B D4N18.C 18 (by norm_num) (by norm_num) (by decide) (by decide) D4N18.symm D4N18.neighbors D4N18.checked

/-! ### `R(B_16, B_20) = 73`, modulus 36 -/
namespace D4N20
def listA : List ℕ := [2, 5, 6, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 25, 30, 31, 34]
def listB : List ℕ := [3, 4, 5, 6, 13, 14, 17, 18, 20, 22, 23, 26, 27, 29, 32, 34]
def A : ℕ := 20447209572
def B : ℕ := 22227083384
/-- the opposites of `B` -/
def C : ℕ := 16119588500
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 17 ∧ listB.length = 16 := by decide +kernel
theorem symm : ∀ x : ZMod 36, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 36 A B C := by decide +kernel
theorem checked : check 36 A B C 16 20 = true := by decide +kernel
end D4N20
theorem ramsey_B16_B20_eq_73 : BookRamsey 16 20 73 :=
  exact4 36 D4N20.A D4N20.B D4N20.C 20 (by norm_num) (by norm_num) (by decide) (by decide) D4N20.symm D4N20.neighbors D4N20.checked

/-! ### `R(B_18, B_22) = 81`, modulus 40 -/
namespace D4N22
def listA : List ℕ := [3, 7, 9, 10, 12, 13, 14, 18, 19, 20, 21, 22, 26, 27, 28, 30, 31, 33, 37]
def listB : List ℕ := [3, 7, 8, 10, 11, 12, 15, 17, 19, 22, 25, 30, 33, 35, 36, 37, 38, 39]
def A : ℕ := 149728032392
def B : ℕ := 1074854010248
/-- the opposites of `B` -/
def C : ℕ := 152247239870
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 19 ∧ listB.length = 18 := by decide +kernel
theorem symm : ∀ x : ZMod 40, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 40 A B C := by decide +kernel
theorem checked : check 40 A B C 18 22 = true := by decide +kernel
end D4N22
theorem ramsey_B18_B22_eq_81 : BookRamsey 18 22 81 :=
  exact4 40 D4N22.A D4N22.B D4N22.C 22 (by norm_num) (by norm_num) (by decide) (by decide) D4N22.symm D4N22.neighbors D4N22.checked

/-! ### `R(B_20, B_24) = 89`, modulus 44 -/
namespace D4N24
def listA : List ℕ := [2, 6, 7, 9, 12, 13, 15, 19, 20, 21, 22, 23, 24, 25, 29, 31, 32, 35, 37, 38, 42]
def listB : List ℕ := [2, 7, 10, 12, 14, 18, 19, 21, 22, 25, 30, 31, 32, 33, 36, 37, 38, 39, 41, 42]
def A : ℕ := 4851769062084
def B : ℕ := 7644008699012
/-- the opposites of `B` -/
def C : ℕ := 4558147844588
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 21 ∧ listB.length = 20 := by decide +kernel
theorem symm : ∀ x : ZMod 44, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 44 A B C := by decide +kernel
theorem checked : check 44 A B C 20 24 = true := by decide +kernel
end D4N24
theorem ramsey_B20_B24_eq_89 : BookRamsey 20 24 89 :=
  exact4 44 D4N24.A D4N24.B D4N24.C 24 (by norm_num) (by norm_num) (by decide) (by decide) D4N24.symm D4N24.neighbors D4N24.checked

/-! ### `R(B_22, B_26) = 97`, modulus 48 -/
namespace D4N26
def listA : List ℕ := [2, 3, 4, 7, 8, 11, 13, 15, 20, 21, 23, 24, 25, 27, 28, 33, 35, 37, 40, 41, 44, 45, 46]
def listB : List ℕ := [3, 6, 9, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 29, 32, 34, 35, 36, 38, 43, 45]
def A : ℕ := 126624690383260
def B : ℕ := 44380466702920
/-- the opposites of `B` -/
def C : ℕ := 40336706073640
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 23 ∧ listB.length = 22 := by decide +kernel
theorem symm : ∀ x : ZMod 48, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 48 A B C := by decide +kernel
theorem checked : check 48 A B C 22 26 = true := by decide +kernel
end D4N26
theorem ramsey_B22_B26_eq_97 : BookRamsey 22 26 97 :=
  exact4 48 D4N26.A D4N26.B D4N26.C 26 (by norm_num) (by norm_num) (by decide) (by decide) D4N26.symm D4N26.neighbors D4N26.checked

/-! ### `R(B_24, B_28) = 105`, modulus 52 -/
namespace D4N28
def listA : List ℕ := [1, 6, 7, 8, 9, 10, 11, 14, 16, 19, 20, 22, 26, 30, 32, 33, 36, 38, 41, 42, 43, 44, 45, 46, 51]
def listB : List ℕ := [0, 2, 4, 7, 8, 14, 21, 22, 25, 26, 27, 30, 31, 32, 36, 38, 39, 40, 42, 43, 45, 47, 50, 51]
def A : ℕ := 2390695907774402
def B : ℕ := 3568816342712725
/-- the opposites of `B` -/
def C : ℕ := 1460429783135911
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 25 ∧ listB.length = 24 := by decide +kernel
theorem symm : ∀ x : ZMod 52, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 52 A B C := by decide +kernel
theorem checked : check 52 A B C 24 28 = true := by decide +kernel
end D4N28
theorem ramsey_B24_B28_eq_105 : BookRamsey 24 28 105 :=
  exact4 52 D4N28.A D4N28.B D4N28.C 28 (by norm_num) (by norm_num) (by decide) (by decide) D4N28.symm D4N28.neighbors D4N28.checked

/-! ### `R(B_26, B_30) = 113`, modulus 56 -/
namespace D4N30
def listA : List ℕ := [3, 4, 5, 6, 9, 10, 12, 14, 15, 17, 21, 25, 27, 28, 29, 31, 35, 39, 41, 42, 44, 46, 47, 50, 51, 52, 53]
def listB : List ℕ := [0, 1, 2, 3, 4, 6, 7, 8, 13, 18, 20, 21, 23, 29, 30, 33, 34, 36, 41, 45, 46, 49, 50, 52, 54, 55]
def A : ℕ := 17124381329380984
def B : ℕ := 60343493267300831
/-- the opposites of `B` -/
def C : ℕ := 69533502102605015
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 27 ∧ listB.length = 26 := by decide +kernel
theorem symm : ∀ x : ZMod 56, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 56 A B C := by decide +kernel
theorem checked : check 56 A B C 26 30 = true := by decide +kernel
end D4N30
theorem ramsey_B26_B30_eq_113 : BookRamsey 26 30 113 :=
  exact4 56 D4N30.A D4N30.B D4N30.C 30 (by norm_num) (by norm_num) (by decide) (by decide) D4N30.symm D4N30.neighbors D4N30.checked

/-! ### `R(B_28, B_32) = 121`, modulus 60 -/
namespace D4N32
def listA : List ℕ := [2, 5, 7, 8, 9, 10, 11, 12, 15, 18, 19, 20, 24, 26, 30, 34, 36, 40, 41, 42, 45, 48, 49, 50, 51, 52, 53, 55, 58]
def listB : List ℕ := [3, 4, 6, 7, 9, 11, 12, 14, 15, 17, 18, 20, 22, 26, 27, 29, 30, 31, 33, 35, 38, 39, 40, 47, 52, 53, 54, 59]
def A : ℕ := 342035064715780004
def B : ℕ := 608128658243508952
/-- the opposites of `B` -/
def C : ℕ := 246410755970179522
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 29 ∧ listB.length = 28 := by decide +kernel
theorem symm : ∀ x : ZMod 60, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 60 A B C := by decide +kernel
theorem checked : check 60 A B C 28 32 = true := by decide +kernel
end D4N32
theorem ramsey_B28_B32_eq_121 : BookRamsey 28 32 121 :=
  exact4 60 D4N32.A D4N32.B D4N32.C 32 (by norm_num) (by norm_num) (by decide) (by decide) D4N32.symm D4N32.neighbors D4N32.checked

/-! ### `R(B_30, B_34) = 129`, modulus 64 -/
namespace D4N34
def listA : List ℕ := [1, 2, 4, 5, 8, 9, 10, 11, 13, 15, 23, 24, 25, 28, 31, 32, 33, 36, 39, 40, 41, 49, 51, 53, 54, 55, 56, 59, 60, 62, 63]
def listB : List ℕ := [2, 3, 6, 8, 9, 10, 14, 18, 20, 21, 22, 23, 27, 28, 29, 30, 32, 34, 35, 37, 39, 41, 45, 48, 51, 52, 54, 56, 57, 62]
def A : ℕ := 15702366983150415670
def B : ℕ := 4852948201922381644
/-- the opposites of `B` -/
def C : ℕ := 7333089711139403140
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 31 ∧ listB.length = 30 := by decide +kernel
theorem symm : ∀ x : ZMod 64, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 64 A B C := by decide +kernel
theorem checked : check 64 A B C 30 34 = true := by decide +kernel
end D4N34
theorem ramsey_B30_B34_eq_129 : BookRamsey 30 34 129 :=
  exact4 64 D4N34.A D4N34.B D4N34.C 34 (by norm_num) (by norm_num) (by decide) (by decide) D4N34.symm D4N34.neighbors D4N34.checked

/-! ### `R(B_32, B_36) = 137`, modulus 68 -/
namespace D4N36
def listA : List ℕ := [2, 3, 5, 6, 7, 8, 9, 12, 14, 15, 22, 23, 27, 28, 30, 32, 34, 36, 38, 40, 41, 45, 46, 53, 54, 56, 59, 60, 61, 62, 63, 65, 66]
def listB : List ℕ := [0, 3, 5, 12, 13, 15, 16, 22, 25, 29, 32, 33, 34, 35, 37, 39, 40, 41, 43, 44, 45, 46, 48, 52, 55, 56, 57, 60, 62, 65, 66, 67]
def A : ℕ := 128649936173677990892
def B : ℕ := 264276147200829009961
/-- the opposites of `B` -/
def C : ℕ := 46238537220805966159
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 33 ∧ listB.length = 32 := by decide +kernel
theorem symm : ∀ x : ZMod 68, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 68 A B C := by decide +kernel
theorem checked : check 68 A B C 32 36 = true := by decide +kernel
end D4N36
theorem ramsey_B32_B36_eq_137 : BookRamsey 32 36 137 :=
  exact4 68 D4N36.A D4N36.B D4N36.C 36 (by norm_num) (by norm_num) (by decide) (by decide) D4N36.symm D4N36.neighbors D4N36.checked

/-! ### `R(B_34, B_38) = 145`, modulus 72 -/
namespace D4N38
def listA : List ℕ := [1, 2, 3, 5, 7, 8, 10, 13, 16, 17, 20, 21, 24, 25, 26, 27, 34, 36, 38, 45, 46, 47, 48, 51, 52, 55, 56, 59, 62, 64, 65, 67, 69, 70, 71]
def listB : List ℕ := [0, 5, 6, 8, 12, 13, 14, 18, 19, 21, 22, 25, 27, 28, 29, 30, 33, 35, 42, 44, 45, 46, 55, 57, 59, 60, 61, 62, 64, 65, 66, 67, 69, 71]
def A : ℕ := 4340288374009586984366
def B : ℕ := 3237007395757170127201
/-- the opposites of `B` -/
def C : ℕ := 241855892285695376875
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 35 ∧ listB.length = 34 := by decide +kernel
theorem symm : ∀ x : ZMod 72, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 72 A B C := by decide +kernel
theorem checked : check 72 A B C 34 38 = true := by decide +kernel
end D4N38
theorem ramsey_B34_B38_eq_145 : BookRamsey 34 38 145 :=
  exact4 72 D4N38.A D4N38.B D4N38.C 38 (by norm_num) (by norm_num) (by decide) (by decide) D4N38.symm D4N38.neighbors D4N38.checked

/-! ### `R(B_36, B_40) = 153`, modulus 76 -/
namespace D4N40
def listA : List ℕ := [1, 3, 5, 6, 10, 16, 17, 18, 21, 24, 26, 27, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 49, 50, 52, 55, 58, 59, 60, 66, 70, 71, 73, 75]
def listB : List ℕ := [0, 2, 3, 5, 6, 7, 9, 11, 13, 14, 17, 19, 22, 25, 26, 27, 29, 30, 31, 32, 39, 40, 42, 48, 52, 53, 57, 58, 59, 60, 61, 66, 71, 72, 73, 75]
def A : ℕ := 50841286623476052329578
def B : ℕ := 54385482898455575292653
/-- the opposites of `B` -/
def C : ℕ := 32665314863616174818363
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 37 ∧ listB.length = 36 := by decide +kernel
theorem symm : ∀ x : ZMod 76, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 76 A B C := by decide +kernel
theorem checked : check 76 A B C 36 40 = true := by decide +kernel
end D4N40
theorem ramsey_B36_B40_eq_153 : BookRamsey 36 40 153 :=
  exact4 76 D4N40.A D4N40.B D4N40.C 40 (by norm_num) (by norm_num) (by decide) (by decide) D4N40.symm D4N40.neighbors D4N40.checked

/-! ### `R(B_38, B_42) = 161`, modulus 80 -/
namespace D4N42
def listA : List ℕ := [2, 3, 6, 10, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 29, 31, 32, 38, 39, 40, 41, 42, 48, 49, 51, 53, 54, 55, 56, 58, 59, 60, 62, 64, 65, 70, 74, 77, 78]
def listB : List ℕ := [0, 1, 2, 3, 9, 10, 15, 16, 18, 21, 25, 27, 29, 30, 32, 33, 35, 40, 42, 44, 48, 52, 55, 57, 58, 60, 61, 62, 64, 65, 68, 69, 70, 71, 75, 76, 78, 79]
def A : ℕ := 473479347651296569427020
def B : ℕ := 1024522262742861655410191
/-- the opposites of `B` -/
def C : ℕ := 1061412444276485173124663
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 39 ∧ listB.length = 38 := by decide +kernel
theorem symm : ∀ x : ZMod 80, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 80 A B C := by decide +kernel
theorem checked : check 80 A B C 38 42 = true := by decide +kernel
end D4N42
theorem ramsey_B38_B42_eq_161 : BookRamsey 38 42 161 :=
  exact4 80 D4N42.A D4N42.B D4N42.C 42 (by norm_num) (by norm_num) (by decide) (by decide) D4N42.symm D4N42.neighbors D4N42.checked

/-! ### `R(B_40, B_44) = 169`, modulus 84 -/
namespace D4N44
def listA : List ℕ := [3, 8, 9, 11, 12, 13, 19, 21, 22, 23, 24, 26, 27, 29, 31, 32, 35, 36, 38, 40, 42, 44, 46, 48, 49, 52, 53, 55, 57, 58, 60, 61, 62, 63, 65, 71, 72, 73, 75, 76, 81]
def listB : List ℕ := [0, 2, 3, 4, 6, 7, 8, 9, 12, 16, 21, 22, 24, 27, 28, 29, 32, 35, 36, 44, 46, 47, 48, 49, 50, 53, 54, 57, 58, 59, 60, 64, 65, 66, 72, 74, 75, 77, 81, 83]
def A : ℕ := 2547771387642318831500040
def B : ℕ := 12301896006032492242998237
/-- the opposites of `B` -/
def C : ℕ := 9034197475165609788184203
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 41 ∧ listB.length = 40 := by decide +kernel
theorem symm : ∀ x : ZMod 84, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 84 A B C := by decide +kernel
theorem checked : check 84 A B C 40 44 = true := by decide +kernel
end D4N44
theorem ramsey_B40_B44_eq_169 : BookRamsey 40 44 169 :=
  exact4 84 D4N44.A D4N44.B D4N44.C 44 (by norm_num) (by norm_num) (by decide) (by decide) D4N44.symm D4N44.neighbors D4N44.checked

end BookDifferences

#print axioms BookDifferences.upper3
#print axioms BookDifferences.upper4
#print axioms BookDifferences.ramsey_B22_B25_eq_95
#print axioms BookDifferences.D3N25.lists
#print axioms BookDifferences.ramsey_B28_B31_eq_119
#print axioms BookDifferences.D3N31.lists
#print axioms BookDifferences.ramsey_B29_B32_eq_123
#print axioms BookDifferences.D3N32.lists
#print axioms BookDifferences.ramsey_B31_B34_eq_131
#print axioms BookDifferences.D3N34.lists
#print axioms BookDifferences.ramsey_B32_B35_eq_135
#print axioms BookDifferences.D3N35.lists
#print axioms BookDifferences.ramsey_B33_B36_eq_139
#print axioms BookDifferences.D3N36.lists
#print axioms BookDifferences.ramsey_B35_B38_eq_147
#print axioms BookDifferences.D3N38.lists
#print axioms BookDifferences.ramsey_B36_B39_eq_151
#print axioms BookDifferences.D3N39.lists
#print axioms BookDifferences.ramsey_B37_B40_eq_155
#print axioms BookDifferences.D3N40.lists
#print axioms BookDifferences.ramsey_B38_B41_eq_159
#print axioms BookDifferences.D3N41.lists
#print axioms BookDifferences.ramsey_B40_B43_eq_167
#print axioms BookDifferences.D3N43.lists
#print axioms BookDifferences.ramsey_B41_B44_eq_171
#print axioms BookDifferences.D3N44.lists
#print axioms BookDifferences.ramsey_B42_B45_eq_175
#print axioms BookDifferences.D3N45.lists
#print axioms BookDifferences.ramsey_B14_B18_eq_65
#print axioms BookDifferences.D4N18.lists
#print axioms BookDifferences.ramsey_B16_B20_eq_73
#print axioms BookDifferences.D4N20.lists
#print axioms BookDifferences.ramsey_B18_B22_eq_81
#print axioms BookDifferences.D4N22.lists
#print axioms BookDifferences.ramsey_B20_B24_eq_89
#print axioms BookDifferences.D4N24.lists
#print axioms BookDifferences.ramsey_B22_B26_eq_97
#print axioms BookDifferences.D4N26.lists
#print axioms BookDifferences.ramsey_B24_B28_eq_105
#print axioms BookDifferences.D4N28.lists
#print axioms BookDifferences.ramsey_B26_B30_eq_113
#print axioms BookDifferences.D4N30.lists
#print axioms BookDifferences.ramsey_B28_B32_eq_121
#print axioms BookDifferences.D4N32.lists
#print axioms BookDifferences.ramsey_B30_B34_eq_129
#print axioms BookDifferences.D4N34.lists
#print axioms BookDifferences.ramsey_B32_B36_eq_137
#print axioms BookDifferences.D4N36.lists
#print axioms BookDifferences.ramsey_B34_B38_eq_145
#print axioms BookDifferences.D4N38.lists
#print axioms BookDifferences.ramsey_B36_B40_eq_153
#print axioms BookDifferences.D4N40.lists
#print axioms BookDifferences.ramsey_B38_B42_eq_161
#print axioms BookDifferences.D4N42.lists
#print axioms BookDifferences.ramsey_B40_B44_eq_169
#print axioms BookDifferences.D4N44.lists
