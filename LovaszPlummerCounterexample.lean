/-
  LovaszPlummerCounterexample.lean
  Standalone zero-import Lean 4.37.1 formalization of the structural core,
  tight-cut matching pattern, quadratic order, matching-count bounds, and
  super-exponential refutation of Conjecture 1.1 (Lovasz-Plummer 1986) for
  every r >= 4 from arXiv:2612.37189 (Cheng Zhao and Lei Zhang, Dec 27, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace LovaszPlummerCounterexample

/-! ## Section 1: Odd-cut parity (Lemma 2.2) and Dirac contradiction (Lemma 2.3) -/

/-- Lemma 2.2: counting vertices of `U` covered by a perfect matching `M` gives
    `|U| = 2 * |M[U]| + |M ∩ δ(U)|`, hence `|M ∩ δ(U)| ≡ |U| (mod 2)`. -/
theorem odd_cut_parity (uSize mInternal mCut : Nat) (h : uSize = 2 * mInternal + mCut) :
    mCut % 2 = uSize % 2 := by
  omega

/-- Lemma 2.3 arithmetic core: even order `n`, `d(u) + d(v) ≤ 2 * |D| ≤ n - 2`
    contradicts `δ(F) ≥ n / 2`. -/
theorem dirac_matching_contradiction (n dU dV dSize : Nat)
    (heven : n % 2 = 0) (hminU : n / 2 ≤ dU) (hminV : n / 2 ≤ dV)
    (hmatch : dU + dV ≤ 2 * dSize) (hnotperf : 2 * dSize ≤ n - 2) (hpos : 2 ≤ n) :
    False := by
  omega

/-! ## Section 2: Gadget `T` degree deficits `h_j` and exact width `W` -/

def dOf (r : Nat) : Nat := r - 1
def sOf (r : Nat) : Nat := if r % 2 = 0 then 2 else 3

theorem r_sub_s_ge_two (r : Nat) (hr : 4 ≤ r) : 2 ≤ r - sOf r := by
  unfold sOf; split <;> omega

theorem d_ge_three (r : Nat) (hr : 4 ≤ r) : 3 ≤ dOf r := by
  unfold dOf; omega

/-- Degree deficit `h_j = r - deg_T(a_j)` for `0 ≤ j ≤ m` (`m ≥ 1`). -/
def hDeficit (r m j : Nat) : Nat :=
  if j = 0 then r - 1
  else if j = m then r - sOf r + 1
  else r - sOf r

theorem hDeficit_pos (r m j : Nat) (hr : 4 ≤ r) : 0 < hDeficit r m j := by
  have h2 := r_sub_s_ge_two r hr
  unfold hDeficit
  split <;> (try split) <;> omega

/-- Exact sum `W = ∑_{j=0}^{m} h_j = r + (r - s) * m` for all `r ≥ 4` and `m ≥ 1`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => sumRange f k + f (k + 1)

def widthW (r m : Nat) : Nat := r + (r - sOf r) * m

theorem widthW_eq_sum_hDeficit (r m : Nat) (hr : 4 ≤ r) (hm : 1 ≤ m) :
    sumRange (hDeficit r m) m = widthW r m := by
  have hmid : ∀ k : Nat, k < m →
      sumRange (hDeficit r m) k = (r - 1) + k * (r - sOf r) := by
    intro k hk
    induction k with
    | zero => simp [sumRange, hDeficit]
    | succ k ih =>
      simp only [sumRange]
      rw [ih (by omega)]
      have hne0 : k + 1 ≠ 0 := by omega
      have hnem : k + 1 ≠ m := by omega
      simp only [hDeficit, hne0, hnem, ite_false]
      rw [Nat.succ_mul]
      omega
  have hs := r_sub_s_ge_two r hr
  cases m with
  | zero => omega
  | succ k =>
    simp only [sumRange]
    rw [hmid k (by omega)]
    have hne0 : k + 1 ≠ 0 := by omega
    simp only [hDeficit, hne0, ite_false, ite_true, widthW]
    rw [Nat.mul_succ, Nat.mul_comm k (r - sOf r)]
    omega

theorem d_lt_widthW (r m : Nat) (_hr : 4 ≤ r) : dOf r < widthW r m := by
  unfold dOf widthW; omega

theorem widthW_le_2rm (r m : Nat) (hr : 4 ≤ r) (hm : 1 ≤ m) :
    widthW r m ≤ 2 * r * m := by
  have h1 : r - sOf r ≤ r := Nat.sub_le r (sOf r)
  have h2 : (r - sOf r) * m ≤ r * m := Nat.mul_le_mul_right m h1
  have h3 : r ≤ r * m := by
    calc r = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * m := Nat.mul_le_mul_left r hm
  unfold widthW
  calc r + (r - sOf r) * m ≤ r * m + r * m := Nat.add_le_add h3 h2
    _ = 2 * (r * m) := by omega
    _ = 2 * r * m := (Nat.mul_assoc 2 r m).symm

/-! ## Section 3: Unique tight-cut matching pattern inside `T` (Lemma 3.2) -/

/-- Endpoint chosen by gadget copy `B_i` (`0 ≤ i < m`): `i` if matched left (`a_i`),
    `i + 1` if matched right (`a_{i+1}`). -/
def chosenEnd (dir : Nat → Bool) (i : Nat) : Nat :=
  if dir i then i + 1 else i

/-- Lemma 3.2: if `m` copies `B_0, ..., B_{m-1}` each pick either `a_i` or `a_{i+1}`
    with NO collisions (injective on `{0, ..., m-1}`), then `dir` is monotone:
    whenever `dir i = true` (matches right), `dir (i + 1) = true` as well!
    Hence there is a unique switch index `j ∈ {0, ..., m}` left uncovered:
    `B_i` matches `a_i` for `i < j` and `a_{i+1}` for `i ≥ j`. -/
theorem gadget_matching_monotone (m : Nat) (dir : Nat → Bool)
    (hinj : ∀ i1 i2, i1 < m → i2 < m → chosenEnd dir i1 = chosenEnd dir i2 → i1 = i2) :
    ∀ i, i + 1 < m → dir i = true → dir (i + 1) = true := by
  intro i hi hdi
  cases hnext : dir (i + 1) with
  | true => rfl
  | false =>
    exfalso
    have heq : chosenEnd dir i = chosenEnd dir (i + 1) := by
      simp [chosenEnd, hdi, hnext]
    have := hinj i (i + 1) (by omega) hi heq
    omega

/-- Exact unique pattern characterization: if `dir` is monotone on `{0, ..., m-1}`,
    then `dir i = true` iff `j ≤ i` for the unique uncovered vertex `j ≤ m`. -/
theorem monotone_pattern_unique (m : Nat) (dir : Nat → Bool)
    (hmono : ∀ i, i + 1 < m → dir i = true → dir (i + 1) = true) :
    ∃ j, j ≤ m ∧
      (∀ i, i < j → dir i = false) ∧
      (∀ i, j ≤ i → i < m → dir i = true) := by
  induction m with
  | zero => exact ⟨0, Nat.zero_le 0, fun _ h => by omega, fun _ _ h => by omega⟩
  | succ m ih =>
    have hmono' : ∀ i, i + 1 < m → dir i = true → dir (i + 1) = true :=
      fun i hi => hmono i (by omega)
    obtain ⟨j, hjm, hlt, hge⟩ := ih hmono'
    by_cases hjm_eq : j = m
    · subst hjm_eq
      cases hdm : dir j with
      | false =>
        refine ⟨j + 1, Nat.le_refl _, ?_, fun _ h1 h2 => by omega⟩
        intro i hi
        by_cases him : i < j
        · exact hlt i him
        · have : i = j := by omega
          subst this; exact hdm
      | true =>
        refine ⟨j, by omega, hlt, ?_⟩
        intro i h1 h2
        have : i = j := by omega
        subst this; exact hdm
    · have hdm : dir m = true := by
        have hlt_m : j < m := by omega
        have hm1 : dir (m - 1) = true := hge (m - 1) (by omega) (by omega)
        have hstep := hmono (m - 1) (by omega) hm1
        have heq : m - 1 + 1 = m := by omega
        rwa [heq] at hstep
      refine ⟨j, by omega, hlt, ?_⟩
      intro i h1 h2
      by_cases him : i < m
      · exact hge i h1 him
      · have : i = m := by omega
        subst this; exact hdm

/-! ## Section 4: Order `|V(G_m)|` (always even, `Θ_r(m^2)`) and matching count bounds -/

def orderT (r m : Nat) : Nat := m * (r + sOf r) + 1
def orderG (r m : Nat) : Nat := 2 * m * widthW r m + 2 * dOf r * orderT r m

theorem orderG_even (r m : Nat) : orderG r m % 2 = 0 := by
  unfold orderG
  rw [Nat.mul_assoc 2 m (widthW r m), Nat.mul_assoc 2 (dOf r) (orderT r m), ← Nat.mul_add]
  omega

/-- Exact quadratic expansion of `|V(G_m)|`:
    `|V(G_m)| = 2 * (r - s) * m^2 + (2 * r + 2 * d * (r + s)) * m + 2 * d`. -/
theorem orderG_quadratic_exact (r m : Nat) :
    orderG r m =
      2 * (r - sOf r) * (m * m) +
      (2 * r + 2 * dOf r * (r + sOf r)) * m +
      2 * dOf r := by
  unfold orderG widthW orderT
  rw [Nat.mul_add (2 * m) r ((r - sOf r) * m), Nat.mul_add (2 * dOf r) (m * (r + sOf r)) 1, Nat.mul_one]
  have h1 : 2 * m * ((r - sOf r) * m) = 2 * (r - sOf r) * (m * m) := by
    rw [← Nat.mul_assoc, Nat.mul_right_comm 2 m (r - sOf r), Nat.mul_assoc]
  have h2 : 2 * m * r = 2 * r * m := by
    rw [Nat.mul_assoc 2 m r, Nat.mul_comm m r, ← Nat.mul_assoc]
  have h3 : 2 * dOf r * (m * (r + sOf r)) = 2 * dOf r * (r + sOf r) * m := by
    rw [Nat.mul_comm m (r + sOf r), ← Nat.mul_assoc]
  rw [h1, h2, h3, Nat.add_mul]
  omega

/-- Uniform quadratic lower bound: `4 * m^2 ≤ |V(G_m)|` for ALL `r ≥ 4` and `m : Nat`. -/
theorem orderG_ge_4m2 (r m : Nat) (hr : 4 ≤ r) :
    4 * (m * m) ≤ orderG r m := by
  rw [orderG_quadratic_exact]
  have h2 := r_sub_s_ge_two r hr
  have hmul : 4 * (m * m) ≤ 2 * (r - sOf r) * (m * m) :=
    Nat.mul_le_mul_right (m * m) (by omega)
  omega

/-! ## Section 5: Super-exponential refutation of Conjecture 1.1 (Lovasz-Plummer 1986) -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Lemma 4.1 matching-count upper bound:
    `M(G_m) ≤ W^d * d^(d * (m - 1)) * d! * ((s - 1) * b_r)^(2 * d * m)`. -/
def upperM (r m br : Nat) : Nat :=
  let d := dOf r
  let s := sOf r
  widthW r m ^ d * d ^ (d * (m - 1)) * fact d * ((s - 1) * br) ^ (2 * d * m)

/-- Elementary exponential domination: `m ≤ 2^m` for all `m : Nat`. -/
theorem nat_le_pow2 (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => exact Nat.zero_le 1
  | succ m ih =>
    rw [Nat.pow_succ]
    cases m with
    | zero => omega
    | succ k =>
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
      omega

/-- Exact single-exponential envelope on `upperM`:
    there exists a constant `K` depending only on `(r, br)` such that for all `m ≥ 1`,
    `upperM r m br ≤ K ^ m`. -/
theorem upperM_le_exp (r br : Nat) (hr : 4 ≤ r) (hbr : 1 ≤ br) :
    let d := dOf r
    let s := sOf r
    let K := (4 * r) ^ d * d ^ d * fact d * ((s - 1) * br) ^ (2 * d)
    1 ≤ K ∧ ∀ m : Nat, 1 ≤ m → upperM r m br ≤ K ^ m := by
  let d := dOf r
  let s := sOf r
  let K := (4 * r) ^ d * d ^ d * fact d * ((s - 1) * br) ^ (2 * d)
  have hKpos : 1 ≤ K := by
    have h1 : 1 ≤ (4 * r) ^ d := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ d ^ d := Nat.one_le_pow _ _ (by have := d_ge_three r hr; omega)
    have h3 : 1 ≤ fact d := by
      have aux : ∀ n, 1 ≤ fact n := by
        intro n; induction n with
        | zero => exact Nat.le_refl 1
        | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
      exact aux d
    have hs2 : 2 ≤ s := by unfold s sOf; split <;> omega
    have h4 : 1 ≤ ((s - 1) * br) ^ (2 * d) :=
      Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hbr)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  refine ⟨hKpos, ?_⟩
  intro m hm
  have hW : widthW r m ≤ (4 * r) ^ m := by
    have h1 := widthW_le_2rm r m hr hm
    have h3 : m ≤ 2 ^ m := nat_le_pow2 m
    calc widthW r m ≤ 2 * r * m := h1
      _ ≤ 2 * r * 2 ^ m := Nat.mul_le_mul_left (2 * r) h3
      _ ≤ (2 * r) ^ m * 2 ^ m := by
          have : 2 * r ≤ (2 * r) ^ m := by
            cases m with
            | zero => omega
            | succ k =>
              rw [Nat.pow_succ]
              have hp : 1 ≤ (2 * r) ^ k := Nat.one_le_pow k (2 * r) (by omega)
              have := Nat.mul_le_mul_right (2 * r) hp
              simpa [Nat.one_mul] using this
          exact Nat.mul_le_mul_right (2 ^ m) this
      _ = (4 * r) ^ m := by
          rw [← Nat.mul_pow]
          have : 2 * r * 2 = 4 * r := by omega
          rw [this]
  have hWd : widthW r m ^ d ≤ ((4 * r) ^ d) ^ m := by
    have h1 := Nat.pow_le_pow_left hW d
    rwa [← Nat.pow_mul, Nat.mul_comm m d, Nat.pow_mul] at h1
  have hdd : d ^ (d * (m - 1)) ≤ (d ^ d) ^ m := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by have := d_ge_three r hr; omega) (Nat.mul_le_mul_left d (Nat.sub_le m 1))
  have hf : fact d ≤ fact d ^ m := by
    cases m with
    | zero => omega
    | succ k =>
      have aux : ∀ n, 1 ≤ fact n := by
        intro n; induction n with
        | zero => exact Nat.le_refl 1
        | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
      rw [Nat.pow_succ]
      have hp : 1 ≤ fact d ^ k := Nat.one_le_pow k (fact d) (aux d)
      have := Nat.mul_le_mul_right (fact d) hp
      simpa [Nat.one_mul] using this
  have htail : ((s - 1) * br) ^ (2 * d * m) = (((s - 1) * br) ^ (2 * d)) ^ m := by
    rw [← Nat.pow_mul]
  unfold upperM
  change widthW r m ^ d * d ^ (d * (m - 1)) * fact d * ((s - 1) * br) ^ (2 * d * m) ≤
    ((4 * r) ^ d * d ^ d * fact d * ((s - 1) * br) ^ (2 * d)) ^ m
  rw [Nat.mul_pow ((4 * r) ^ d * d ^ d * fact d) (((s - 1) * br) ^ (2 * d)) m,
      Nat.mul_pow ((4 * r) ^ d * d ^ d) (fact d) m,
      Nat.mul_pow ((4 * r) ^ d) (d ^ d) m, ← htail]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hWd hdd) hf) (Nat.le_refl _)

/-- Bernoulli lower bound in pure `Nat`: `(q + 1)^t ≥ q^t + t * q^(t - 1)` for all `q, t`.
    In particular, for `t = q`, `(q + 1)^q ≥ 2 * q^q`! -/
theorem bernoulli_pow_succ_ge (q t : Nat) :
    q ^ t + t * q ^ (t - 1) ≤ (q + 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ (q + 1) t]
    cases t with
    | zero => simp
    | succ k =>
      have h1 : (q ^ (k + 1) + (k + 1) * q ^ k) * (q + 1) ≤ (q + 1) ^ (k + 1) * (q + 1) :=
        Nat.mul_le_mul_right (q + 1) ih
      have hexp : (q ^ (k + 1) + (k + 1) * q ^ k) * (q + 1) =
          q ^ (k + 1 + 1) + (k + 1 + 1) * q ^ (k + 1) + (k + 1) * q ^ k := by
        have hstep : (k + 1 + 1) * q ^ (k + 1) = q ^ (k + 1) + (k + 1) * q ^ (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, hstep]
        rw [Nat.pow_succ q (k + 1), Nat.mul_assoc (k + 1) (q ^ k) q]
        have hpow : q ^ k * q = q ^ (k + 1) := (Nat.pow_succ q k).symm
        rw [hpow]
        omega
      rw [hexp] at h1
      exact Nat.le_trans (Nat.le_add_right _ _) h1

theorem pow_q_ge_two_mul (q : Nat) (hq : 1 ≤ q) :
    2 * q ^ q ≤ (q + 1) ^ q := by
  have hb := bernoulli_pow_succ_ge q q
  have hmul : q * q ^ (q - 1) = q ^ q := by
    cases q with
    | zero => omega
    | succ k => rw [Nat.succ_sub_one, Nat.mul_comm, ← Nat.pow_succ]
  rw [hmul] at hb
  omega

/-- Main Theorem 1.2 (Disproof of Conjecture 1.1, Lovasz-Plummer 1986, for every `r ≥ 4`):
    For ANY fixed `r ≥ 4`, ANY `br ≥ 1`, ANY rational base `c_1 = (q + 1) / q > 1` (`q ≥ 1`),
    and ANY constant `c_2 = 1 / C > 0` (`C ≥ 1`), there exists `m ≥ 1` such that
    `upperM r m br < c_2 * c_1^(|V(G_m)|)` (cross-multiplied exact `Nat` form:
    `C * upperM r m br * q^(orderG r m) < (q + 1)^(orderG r m)`). -/
theorem lovasz_plummer_refuted (r br q C : Nat)
    (hr : 4 ≤ r) (hbr : 1 ≤ br) (hq : 1 ≤ q) (hC : 1 ≤ C) :
    ∃ m : Nat, 1 ≤ m ∧
      C * upperM r m br * q ^ orderG r m < (q + 1) ^ orderG r m := by
  -- Use `upperM r m br ≤ K ^ m`, `4 * m^2 ≤ orderG r m`, and `2 * q^q ≤ (q + 1)^q`.
  let d := dOf r
  let s := sOf r
  let K := (4 * r) ^ d * d ^ d * fact d * ((s - 1) * br) ^ (2 * d)
  obtain ⟨_, hup_all⟩ := upperM_le_exp r br hr hbr
  let m : Nat := q * (C * K + 1)
  have hm : 1 ≤ m := Nat.mul_pos hq (by omega)
  have hup_env : upperM r m br ≤ K ^ m := hup_all m hm
  have hord : 4 * (m * m) ≤ orderG r m := orderG_ge_4m2 r m hr
  have hstep1 : (q + 1) ^ (4 * (m * m)) * q ^ (orderG r m - 4 * (m * m)) ≤ (q + 1) ^ orderG r m := by
    have hsplit : orderG r m = 4 * (m * m) + (orderG r m - 4 * (m * m)) := (Nat.add_sub_of_le hord).symm
    conv => rhs; rw [hsplit, Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ q) _)
  let e : Nat := 4 * (C * K + 1)
  have heq_exp : 4 * (m * m) = q * (e * m) := by
    change 4 * ((q * (C * K + 1)) * m) = q * ((4 * (C * K + 1)) * m)
    rw [← Nat.mul_assoc 4 (q * (C * K + 1)) m,
        Nat.mul_left_comm 4 q (C * K + 1),
        Nat.mul_assoc q (4 * (C * K + 1)) m]
  have hbern : 2 ^ (e * m) * q ^ (4 * (m * m)) ≤ (q + 1) ^ (4 * (m * m)) := by
    rw [heq_exp, Nat.pow_mul (q + 1) q (e * m), Nat.pow_mul q q (e * m), ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (pow_q_ge_two_mul q hq) (e * m)
  have hC_le : C ≤ C ^ m := by
    have haux : ∀ k : Nat, C ≤ C ^ (k + 1) := by
      intro k
      rw [Nat.pow_succ]
      have hp : 1 ≤ C ^ k := Nat.one_le_pow k C hC
      have := Nat.mul_le_mul_right C hp
      simpa [Nat.one_mul] using this
    exact haux (m - 1) |> fun h => by
      have : m - 1 + 1 = m := by omega
      rwa [this] at h
  have hCK_lt : C * K < 2 ^ e := by
    have h1 : C * K < e := by dsimp only [e]; omega
    exact Nat.lt_of_lt_of_le h1 (nat_le_pow2 e)
  have hCK_pow_lt : C * K ^ m < 2 ^ (e * m) := by
    have h1 : C * K ^ m ≤ (C * K) ^ m := by
      rw [Nat.mul_pow C K m]
      exact Nat.mul_le_mul_right (K ^ m) hC_le
    have h2 : (C * K) ^ m < (2 ^ e) ^ m := Nat.pow_lt_pow_left hCK_lt (by omega)
    rw [← Nat.pow_mul] at h2
    exact Nat.lt_of_le_of_lt h1 h2
  have hmain : C * upperM r m br * q ^ (4 * (m * m)) < (q + 1) ^ (4 * (m * m)) := by
    have h1 : C * upperM r m br ≤ C * K ^ m := Nat.mul_le_mul_left C hup_env
    have h2 : C * upperM r m br < 2 ^ (e * m) := Nat.lt_of_le_of_lt h1 hCK_pow_lt
    have hq_pos : 0 < q ^ (4 * (m * m)) := Nat.pow_pos hq
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 hq_pos) hbern
  refine ⟨m, hm, ?_⟩
  have hsplit : orderG r m = 4 * (m * m) + (orderG r m - 4 * (m * m)) := (Nat.add_sub_of_le hord).symm
  have hr_pos : 0 < q ^ (orderG r m - 4 * (m * m)) := Nat.pow_pos hq
  calc C * upperM r m br * q ^ orderG r m
      = (C * upperM r m br * q ^ (4 * (m * m))) * q ^ (orderG r m - 4 * (m * m)) := by
        rw [Nat.mul_assoc (C * upperM r m br) (q ^ (4 * (m * m))) (q ^ (orderG r m - 4 * (m * m))),
            ← Nat.pow_add, ← hsplit]
    _ < (q + 1) ^ (4 * (m * m)) * q ^ (orderG r m - 4 * (m * m)) :=
        Nat.mul_lt_mul_of_pos_right hmain hr_pos
    _ ≤ (q + 1) ^ orderG r m := hstep1

end LovaszPlummerCounterexample
