import OMAStatements.S_oeis_a227637
import Mathlib

namespace OMA.P_oeis_a227637

open OMA.S_oeis_a227637

/-! ### Column comparisons as a three-state machine (0 = equal, 1 = less, 2 = greater) -/

/-- update of a comparison status by one more pair of bits -/
def stF (s p q : ℕ) : ℕ :=
  if s = 1 then 1 else if s = 2 then 2 else if p = q then 0 else if p < q then 1 else 2

/-- the relation a status records -/
def Rel (s x y : ℕ) : Prop := (s = 0 ∧ x = y) ∨ (s = 1 ∧ x < y) ∨ (s = 2 ∧ y < x)

lemma bit_le (r c : ℕ) : bit r c ≤ 1 := by
  unfold bit; have := Nat.mod_lt (r / 2 ^ (2 - c)) (by norm_num : 0 < 2); omega

/-- final status after reading further rows -/
def fin (c c' : ℕ) (s : ℕ) (rest : List ℕ) : ℕ :=
  rest.foldl (fun s r => stF s (bit r c) (bit r c')) s

lemma rel_step (c c' r s x y : ℕ) (h : Rel s x y) :
    Rel (stF s (bit r c) (bit r c')) (2 * x + bit r c) (2 * y + bit r c') := by
  have h1 := bit_le r c; have h2 := bit_le r c'
  unfold Rel at *; unfold stF
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp only [show (0:ℕ) ≠ 1 by norm_num, show (0:ℕ) ≠ 2 by norm_num, if_false]
    split_ifs <;> omega
  · simp; omega
  · simp; omega

lemma fold_le (c c' : ℕ) : ∀ (rest : List ℕ) (s x y : ℕ), Rel s x y →
    (rest.foldl (fun a r => 2 * a + bit r c) x ≤ rest.foldl (fun a r => 2 * a + bit r c') y ↔
      fin c c' s rest ≠ 2)
  | [], s, x, y, h => by
      unfold fin Rel at *; simp only [List.foldl_nil]; omega
  | r :: rest, s, x, y, h => by
      simp only [List.foldl_cons, fin]
      exact fold_le c c' rest _ _ _ (rel_step c c' r s x y h)

lemma column_cons (v : ℕ) (rest : List ℕ) (c : ℕ) :
    column (v :: rest) c = rest.foldl (fun a r => 2 * a + bit r c) (bit v c) := by
  simp [column]

lemma rel_init (p q : ℕ) : Rel (stF 0 p q) p q := by
  unfold Rel stF
  by_cases h : p = q <;> by_cases h' : p < q <;> simp [h, h'] <;> omega

/-- the row condition of `sequence` in terms of the status machine -/
lemma cond_iff (v : ℕ) (rest : List ℕ) :
    (column (v :: rest) 0 ≤ column (v :: rest) 1 && column (v :: rest) 1 ≤ column (v :: rest) 2)
      = true ↔
    fin 0 1 (stF 0 (bit v 0) (bit v 1)) rest ≠ 2 ∧ fin 1 2 (stF 0 (bit v 1) (bit v 2)) rest ≠ 2 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, column_cons]
  rw [fold_le 0 1 rest _ _ _ (rel_init _ _), fold_le 1 2 rest _ _ _ (rel_init _ _)]

/-! ### Codes reachable from a machine state -/

abbrev St := ℕ × ℕ × ℕ

/-- patterns of all admissible continuations of a first row in state `q` -/
def codesFrom (q : St) (m : ℕ) : List ℕ :=
  ((binaryRows m q.1).filter
      (fun rest => decide (fin 0 1 q.2.1 rest ≠ 2) && decide (fin 1 2 q.2.2 rest ≠ 2))).map
    (fun rest => pattern (q.1 :: rest))

def codesT (T : List St) (m : ℕ) : List ℕ := T.flatMap (fun q => codesFrom q m)

def letter (v w : ℕ) : ℕ := blockValue v w 0 + 2 * blockValue v w 1

def nxt (q : St) (w : ℕ) : St := (w, stF q.2.1 (bit w 0) (bit w 1), stF q.2.2 (bit w 1) (bit w 2))

def delta (T : List St) (d : ℕ) : List St :=
  T.flatMap (fun q => ((((List.range 8).drop q.1).filter (fun w => letter q.1 w = d)).map (nxt q)).filter
    (fun q' => decide (q'.2.1 ≠ 2) && decide (q'.2.2 ≠ 2)))

lemma mem_drop_range (v w : ℕ) : w ∈ (List.range 8).drop v ↔ v ≤ w ∧ w < 8 := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_drop, List.length_range] at hi
    simp only [List.getElem_drop, List.getElem_range]; omega
  · rintro ⟨h1, h2⟩
    refine ⟨w - v, by simp only [List.length_drop, List.length_range]; omega, ?_⟩
    simp only [List.getElem_drop, List.getElem_range]; omega

lemma letter_lt (v w : ℕ) : letter v w < 4 := by
  unfold letter blockValue; dsimp only; split_ifs <;> omega

lemma fin_two (c c' : ℕ) : ∀ rest : List ℕ, fin c c' 2 rest = 2
  | [] => rfl
  | r :: rest => by
      simp only [fin, List.foldl_cons]
      have : stF 2 (bit r c) (bit r c') = 2 := by simp [stF]
      rw [this]; exact fin_two c c' rest

lemma mem_codesFrom_succ (q : St) (m x : ℕ) :
    x ∈ codesFrom q (m + 1) ↔
      ∃ w, q.1 ≤ w ∧ w < 8 ∧ ∃ y ∈ codesFrom (nxt q w) m, x = letter q.1 w + 4 * y := by
  unfold codesFrom
  simp only [List.mem_map, List.mem_filter, binaryRows, List.mem_flatMap, mem_drop_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨rest, ⟨⟨w, ⟨h1, h2⟩, hr⟩, hf1, hf2⟩, rfl⟩
    obtain ⟨r', hr', rfl⟩ := hr
    exact ⟨w, h1, h2, pattern (w :: r'), ⟨r', ⟨hr', hf1, hf2⟩, rfl⟩, rfl⟩
  · rintro ⟨w, h1, h2, y, ⟨r', ⟨hr', hf1, hf2⟩, rfl⟩, rfl⟩
    exact ⟨w :: r', ⟨⟨w, ⟨h1, h2⟩, ⟨r', hr', rfl⟩⟩, hf1, hf2⟩, rfl⟩

lemma codesFrom_bad (q : St) (m : ℕ) (h : q.2.1 = 2 ∨ q.2.2 = 2) : codesFrom q m = [] := by
  unfold codesFrom
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro rest _
  rcases h with h | h <;> simp [h, fin_two]

lemma mem_codesT (T : List St) (m x : ℕ) : x ∈ codesT T m ↔ ∃ q ∈ T, x ∈ codesFrom q m := by
  simp [codesT, List.mem_flatMap]

lemma mem_digit (T : List St) (m d x : ℕ) :
    x ∈ (codesT T (m + 1)).filterMap (fun v => if v % 4 = d then some (v / 4) else none) ↔
      x ∈ codesT (delta T d) m := by
  rw [List.mem_filterMap, mem_codesT]
  constructor
  · rintro ⟨y, hy, hx⟩
    rw [mem_codesT] at hy
    obtain ⟨q, hq, hy⟩ := hy
    rw [mem_codesFrom_succ] at hy
    obtain ⟨w, h1, h2, z, hz, rfl⟩ := hy
    have hl := letter_lt q.1 w
    split_ifs at hx with hd
    · simp only [Option.some.injEq] at hx
      have e1 : (letter q.1 w + 4 * z) % 4 = letter q.1 w := by omega
      have e2 : (letter q.1 w + 4 * z) / 4 = z := by omega
      rw [e1] at hd; rw [e2] at hx; subst hx
      refine ⟨nxt q w, ?_, hz⟩
      have hgood : ¬ ((nxt q w).2.1 = 2 ∨ (nxt q w).2.2 = 2) := by
        intro hb; rw [codesFrom_bad _ _ hb] at hz; simp at hz
      simp only [delta, List.mem_flatMap, List.mem_filter, List.mem_map, mem_drop_range,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨q, hq, ⟨w, ⟨⟨h1, h2⟩, hd⟩, rfl⟩, by tauto, by tauto⟩
  · rintro ⟨q', hq', hx⟩
    simp only [delta, List.mem_flatMap, List.mem_filter, List.mem_map, mem_drop_range,
      Bool.and_eq_true, decide_eq_true_eq] at hq'
    obtain ⟨q, hq, ⟨w, ⟨⟨h1, h2⟩, hd⟩, rfl⟩, -, -⟩ := hq'
    have hl := letter_lt q.1 w
    refine ⟨letter q.1 w + 4 * x, (mem_codesT _ _ _).2 ⟨q, hq, (mem_codesFrom_succ _ _ _).2
      ⟨w, h1, h2, x, hx, rfl⟩⟩, ?_⟩
    have e1 : (letter q.1 w + 4 * x) % 4 = letter q.1 w := by omega
    have e2 : (letter q.1 w + 4 * x) / 4 = x := by omega
    rw [e1, e2, if_pos hd]

/-! ### `distinct` only depends on membership -/

lemma distinct_congr : ∀ (h : ℕ) (l1 l2 : List ℕ), (∀ x, x ∈ l1 ↔ x ∈ l2) →
    distinct h l1 = distinct h l2
  | 0, l1, l2, hl => by
      have : l1.isEmpty = l2.isEmpty := by
        rcases l1 with _ | ⟨a, l1⟩ <;> rcases l2 with _ | ⟨b, l2⟩
        · rfl
        · exact absurd ((hl b).2 (by simp)) (by simp)
        · exact absurd ((hl a).1 (by simp)) (by simp)
        · rfl
      simp only [distinct, this]
  | h + 1, l1, l2, hl => by
      have : l1.isEmpty = l2.isEmpty := by
        rcases l1 with _ | ⟨a, l1⟩ <;> rcases l2 with _ | ⟨b, l2⟩
        · rfl
        · exact absurd ((hl b).2 (by simp)) (by simp)
        · exact absurd ((hl a).1 (by simp)) (by simp)
        · rfl
      simp only [distinct, this]
      congr 1
      refine Finset.sum_congr rfl (fun d _ => distinct_congr h _ _ (fun x => ?_))
      simp only [List.mem_filterMap]
      exact ⟨fun ⟨y, hy, e⟩ => ⟨y, (hl y).1 hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, (hl y).2 hy, e⟩⟩

lemma distinct_nil : ∀ h : ℕ, distinct h [] = 0
  | 0 => rfl
  | _ + 1 => rfl

lemma distinct_succ (h : ℕ) (L : List ℕ) :
    distinct (h + 1) L = ∑ d ∈ Finset.range 4,
      distinct h (L.filterMap fun v => if v % 4 = d then some (v / 4) else none) := by
  rcases L with _ | ⟨a, L⟩
  · simp [distinct, distinct_nil]
  · simp [distinct]

def D (T : List St) (m : ℕ) : ℕ := distinct m (codesT T m)

lemma D_succ (T : List St) (m : ℕ) : D T (m + 1) = ∑ d ∈ Finset.range 4, D (delta T d) m := by
  unfold D; rw [distinct_succ]
  exact Finset.sum_congr rfl (fun d _ => distinct_congr _ _ _ (fun x => mem_digit T m d x))

lemma D_congr (T T' : List St) (m : ℕ) (h : ∀ q, q ∈ T ↔ q ∈ T') : D T m = D T' m := by
  unfold D
  exact distinct_congr _ _ _ (fun x => by rw [mem_codesT, mem_codesT]; simp only [h])

/-! ### The eleven reachable state sets -/

def TT : Fin 11 → List St := ![
  [(0,0,0),(1,0,1),(3,1,0),(7,0,0)],
  [(0,0,0),(1,0,1),(2,1,1),(3,1,0),(3,1,1),(4,1,0),(6,0,1),(7,0,0),(7,0,1),(7,1,0)],
  [(5,1,1)],
  [(0,0,0),(1,0,1),(2,1,1),(3,1,0),(3,1,1),(4,1,0),(4,1,1),(5,1,1),(6,0,1),(6,1,1),(7,0,0),
    (7,0,1),(7,1,0),(7,1,1)],
  [(7,1,0)],
  [(3,1,1),(5,1,1),(7,0,1),(7,1,1)],
  [(6,1,1),(7,1,1)],
  [(6,1,1),(7,1,0),(7,1,1)],
  [(3,1,1),(4,1,1),(5,1,1),(6,1,1),(7,0,1),(7,1,1)],
  [(7,1,1)],
  [(5,1,1),(7,1,1)]]

def tr : Fin 11 → Fin 4 → Option (Fin 11) := ![
  ![some 1, none, some 2, none],
  ![some 3, some 4, some 5, none],
  ![some 2, some 6, none, none],
  ![some 3, some 7, some 5, none],
  ![some 4, none, none, none],
  ![some 8, some 6, some 2, none],
  ![some 6, none, some 9, none],
  ![some 7, none, some 9, none],
  ![some 8, some 6, some 10, none],
  ![some 9, none, none, none],
  ![some 10, some 6, none, none]]

def Tj (i : Fin 11) (d : Fin 4) : List St :=
  match tr i d with
  | some j => TT j
  | none => []

lemma delta_ok : ∀ i : Fin 11, ∀ d : Fin 4,
    ((delta (TT i) d).all (fun q => decide (q ∈ Tj i d)) &&
      (Tj i d).all (fun q => decide (q ∈ delta (TT i) d))) = true := by
  decide

lemma delta_mem (i : Fin 11) (d : Fin 4) (q : St) : q ∈ delta (TT i) d ↔ q ∈ Tj i d := by
  have h := delta_ok i d
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1 q, h.2 q⟩

lemma D_nil (m : ℕ) : D [] m = 0 := by
  simp [D, codesT, distinct_nil]

def e (o : Option (Fin 11)) (X : Fin 11 → ℤ) : ℤ :=
  match o with
  | some j => X j
  | none => 0

def F (X : Fin 11 → ℤ) (i : Fin 11) : ℤ :=
  e (tr i 0) X + e (tr i 1) X + e (tr i 2) X + e (tr i 3) X

lemma D_Tj (i : Fin 11) (d : Fin 4) (m : ℕ) :
    (D (delta (TT i) d) m : ℤ) = e (tr i d) (fun j => (D (TT j) m : ℤ)) := by
  rw [D_congr _ _ m (delta_mem i d)]
  unfold Tj e
  rcases tr i d with _ | j
  · simp [D_nil]
  · rfl

def W : ℕ → Fin 11 → ℤ
  | 0 => fun _ => 1
  | m + 1 => F (W m)

lemma D0 : ∀ i : Fin 11, D (TT i) 0 = 1 := by decide

lemma V_eq : ∀ m : ℕ, (fun i => (D (TT i) m : ℤ)) = W m
  | 0 => by funext i; simp [W, D0]
  | m + 1 => by
      funext i
      rw [W, ← V_eq m, D_succ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add]
      have h0 := D_Tj i 0 m; have h1 := D_Tj i 1 m; have h2 := D_Tj i 2 m; have h3 := D_Tj i 3 m
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      rw [h0, h1, h2]
      simp only [F]
      congr 1

/-- the five-fold difference of `W` -/
def comb (n : ℕ) (i : Fin 11) : ℤ :=
  W (n + 5) i - 5 * W (n + 4) i + 10 * W (n + 3) i - 10 * W (n + 2) i + 5 * W (n + 1) i - W n i

lemma e_lin (o : Option (Fin 11)) (a b c d f g : Fin 11 → ℤ) :
    e o a - 5 * e o b + 10 * e o c - 10 * e o d + 5 * e o f - e o g =
      e o (fun j => a j - 5 * b j + 10 * c j - 10 * d j + 5 * f j - g j) := by
  cases o <;> simp [e]

lemma W_succ (m : ℕ) : W (m + 1) = F (W m) := rfl

lemma comb_succ (n : ℕ) : comb (n + 1) = F (comb n) := by
  funext i
  show F (W (n + 5)) i - 5 * F (W (n + 4)) i + 10 * F (W (n + 3)) i - 10 * F (W (n + 2)) i +
    5 * F (W (n + 1)) i - F (W n) i = F (comb n) i
  have key : ∀ o, e o (W (n + 5)) - 5 * e o (W (n + 4)) + 10 * e o (W (n + 3)) -
      10 * e o (W (n + 2)) + 5 * e o (W (n + 1)) - e o (W n) = e o (comb n) := fun o => by
    cases o <;> simp [e, comb]
  simp only [F]
  linear_combination key (tr i 0) + key (tr i 1) + key (tr i 2) + key (tr i 3)

lemma comb_base : ∀ i, comb 2 i = 0 := by decide

lemma F_zero : F (fun _ => 0) = fun _ => 0 := by
  funext i; simp only [F]
  rcases tr i 0 <;> rcases tr i 1 <;> rcases tr i 2 <;> rcases tr i 3 <;> simp [e]

lemma comb_zero : ∀ n, comb (n + 2) = fun _ => 0
  | 0 => funext comb_base
  | n + 1 => by rw [show n + 1 + 2 = (n + 2) + 1 by ring, comb_succ, comb_zero n, F_zero]

/-! ### Linking `sequence` to the machine -/

def init (v : ℕ) : St := (v, stF 0 (bit v 0) (bit v 1), stF 0 (bit v 1) (bit v 2))

lemma init_ok : ∀ v : Fin 8, (init v ∈ TT 0) ∨ ((init v).2.1 = 2 ∨ (init v).2.2 = 2) := by decide

lemma TT0_init : ∀ q ∈ TT 0, ∃ v : Fin 8, q = init v := by decide

lemma mem_rows (n x : ℕ) :
    x ∈ ((binaryRows (n + 1) 0).filter
        (fun a => column a 0 ≤ column a 1 && column a 1 ≤ column a 2)).map pattern ↔
      x ∈ codesT (TT 0) n := by
  rw [mem_codesT]
  simp only [List.mem_map, List.mem_filter, binaryRows, List.mem_flatMap, mem_drop_range]
  constructor
  · rintro ⟨rows, ⟨⟨v, ⟨-, hv⟩, ⟨rest, hrest, rfl⟩⟩, hc⟩, rfl⟩
    rw [cond_iff] at hc
    rcases init_ok ⟨v, hv⟩ with h | h
    · refine ⟨init v, h, ?_⟩
      simp only [codesFrom, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨rest, ⟨hrest, hc⟩, rfl⟩
    · exfalso; rcases h with h | h
      · exact hc.1 (by simp only [init] at h; rw [h]; exact fin_two _ _ _)
      · exact hc.2 (by simp only [init] at h; rw [h]; exact fin_two _ _ _)
  · rintro ⟨q, hq, hx⟩
    obtain ⟨v, rfl⟩ := TT0_init q hq
    simp only [codesFrom, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨rest, ⟨hrest, hc⟩, rfl⟩ := hx
    refine ⟨(v : ℕ) :: rest, ⟨⟨v, ⟨Nat.zero_le _, v.2⟩, ⟨rest, hrest, rfl⟩⟩, ?_⟩, rfl⟩
    rw [cond_iff]; exact hc

lemma seq_eq (n : ℕ) : sequence (n + 1) = W (n + 1) 0 := by
  rw [← V_eq]
  simp only [OMA.S_oeis_a227637.sequence]
  rw [if_neg (Nat.succ_ne_zero n)]
  congr 1
  unfold D
  exact distinct_congr _ _ _ (mem_rows (n + 1))

lemma W_vals : W 1 0 = 2 ∧ W 2 0 = 5 ∧ W 3 0 = 11 ∧ W 4 0 = 23 ∧ W 5 0 = 44 ∧ W 6 0 = 78 := by
  decide

lemma rel (k : ℕ) : sequence (k + 7) = 5 * sequence (k + 6) - 10 * sequence (k + 5) +
    10 * sequence (k + 4) - 5 * sequence (k + 3) + sequence (k + 2) := by
  have h := congrFun (comb_zero k) 0
  simp only [comb] at h
  rw [show k + 7 = (k + 6) + 1 by ring, seq_eq, show k + 6 = (k + 5) + 1 by ring, seq_eq,
    show k + 5 = (k + 4) + 1 by ring, seq_eq, show k + 4 = (k + 3) + 1 by ring, seq_eq,
    show k + 3 = (k + 2) + 1 by ring, seq_eq, show k + 2 = (k + 1) + 1 by ring, seq_eq]
  rw [show k + 2 + 5 = k + 6 + 1 by ring, show k + 2 + 4 = k + 5 + 1 by ring,
    show k + 2 + 3 = k + 4 + 1 by ring, show k + 2 + 2 = k + 3 + 1 by ring,
    show k + 2 + 1 = k + 2 + 1 by ring] at h
  linarith

lemma s0 : sequence 0 = 0 := by simp [OMA.S_oeis_a227637.sequence]
lemma s1 : sequence 1 = 2 := (seq_eq 0).trans W_vals.1
lemma s2 : sequence 2 = 5 := (seq_eq 1).trans W_vals.2.1
lemma s3 : sequence 3 = 11 := (seq_eq 2).trans W_vals.2.2.1
lemma s4 : sequence 4 = 23 := (seq_eq 3).trans W_vals.2.2.2.1
lemma s5 : sequence 5 = 44 := (seq_eq 4).trans W_vals.2.2.2.2.1
lemma s6 : sequence 6 = 78 := (seq_eq 5).trans W_vals.2.2.2.2.2

lemma first (n : ℕ) : lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n =
    numerator n := by
  match n with
  | 0 => norm_num [lag, numerator, s0]
  | 1 => norm_num [lag, numerator, s0, s1]
  | 2 => norm_num [lag, numerator, s0, s1, s2]
  | 3 => norm_num [lag, numerator, s0, s1, s2, s3]
  | 4 => norm_num [lag, numerator, s0, s1, s2, s3, s4]
  | 5 => norm_num [lag, numerator, s0, s1, s2, s3, s4, s5]
  | 6 => norm_num [lag, numerator, s0, s1, s2, s3, s4, s5, s6]
  | m + 7 =>
      have h := rel m
      simp only [lag, numerator, show m + 7 ≠ 1 by omega, show m + 7 ≠ 2 by omega,
        show m + 7 ≠ 3 by omega, show m + 7 ≠ 4 by omega, show m + 7 ≠ 5 by omega,
        show m + 7 ≠ 6 by omega, if_false, show (0:ℕ) ≤ m + 7 by omega, show 1 ≤ m + 7 by omega,
        show 2 ≤ m + 7 by omega, show 3 ≤ m + 7 by omega, show 4 ≤ m + 7 by omega,
        show 5 ≤ m + 7 by omega, if_true, show m + 7 - 0 = m + 7 by omega,
        show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
        show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
        show m + 7 - 5 = m + 2 by omega]
      linarith

end OMA.P_oeis_a227637

open OMA.P_oeis_a227637 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227637.main := ⟨first, rel⟩
