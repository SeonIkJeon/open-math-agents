import OMAStatements.S_oeis_a237598
import Mathlib

/-!
Disproof of the second part at `n = 1471`: the 1471st prime is 12301, and `π(1471 k)` is not a
triangular number for any `1 ≤ k ≤ 6152`.

Everything is one kernel computation with no stored table. A bit mask of the primes up to
`1471 * 6152` is built by the sieve of Eratosthenes on binary numbers. The primes in a window
`x` of at most 2048 bits are counted by `(x * R &&& M) % (2 ^ 2049 - 1)`: `R` repeats `x` 2048
times at spacing 2048, `M` keeps bit `i` of copy `i`, and the residue adds those bits up.
-/

open OMA.S_oeis_a237598

namespace A237598

/-- Forces the argument to a numeral before it is used (keeps kernel evaluation linear). -/
def f1 {β : Type} (g : ℕ → β) : ℕ → β
  | 0 => g 0
  | a + 1 => g (a + 1)

theorem f1_eq {β : Type} (g : ℕ → β) (a : ℕ) : f1 g a = g a := by cases a <;> rfl

def f2 {β : Type} (g : ℕ → ℕ → β) : ℕ → ℕ → β
  | 0, 0 => g 0 0
  | 0, b + 1 => g 0 (b + 1)
  | a + 1, 0 => g (a + 1) 0
  | a + 1, b + 1 => g (a + 1) (b + 1)

theorem f2_eq {β : Type} (g : ℕ → ℕ → β) (a b : ℕ) : f2 g a b = g a b := by
  cases a <;> cases b <;> rfl

/-- `2 ^ l` steps of `g` on a pair, by repeated doubling. -/
def it (g : ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => g a b
  | l + 1, a, b => match it g l a b with
    | (x, y) => f2 (it g l) x y

theorem it_inv (g : ℕ → ℕ → ℕ × ℕ) (J : ℕ → ℕ → Prop)
    (hg : ∀ k c, J k c → (g k c).1 = k + 1 ∧ J (k + 1) (g k c).2) :
    ∀ l k c, J k c → (it g l k c).1 = k + 2 ^ l ∧ J (k + 2 ^ l) (it g l k c).2
  | 0, k, c, h => hg k c h
  | l + 1, k, c, h => by
    obtain ⟨h1, h2⟩ := it_inv g J hg l k c h
    rw [it]
    generalize it g l k c = s at h1 h2
    obtain ⟨x, y⟩ := s
    simp only at h1 h2
    subst h1
    obtain ⟨h3, h4⟩ := it_inv g J hg l _ y h2
    rw [show k + 2 ^ (l + 1) = k + 2 ^ l + 2 ^ l by ring]
    simpa only [f2_eq] using ⟨h3, h4⟩

/-- Bits exactly at the multiples `d * j`, `j < 2 ^ l`. -/
def ms (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => f1 (fun m => m ||| m <<< (d * 2 ^ l)) (ms d l)

theorem ms_bit (d : ℕ) (hd : 0 < d) :
    ∀ l i, (ms d l).testBit i = true ↔ i < d * 2 ^ l ∧ d ∣ i
  | 0, i => by
    rw [ms, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; exact ⟨by simpa using hd, dvd_zero d⟩
    · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 (by simpa using h1)
  | l + 1, i => by
    have hk : d ∣ d * 2 ^ l := dvd_mul_right _ _
    have e2 : d * (2 ^ l * 2) = d * 2 ^ l + d * 2 ^ l := by ring
    rw [ms, f1_eq, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ms_bit d hd l, ms_bit d hd l, pow_succ]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, (Nat.dvd_sub_iff_left h0 hk).1 h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : i < d * 2 ^ l
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨by omega, by omega, Nat.dvd_sub h2 hk⟩

theorem mul_ms (s x : ℕ) (hs : 0 < s) (hx : x < 2 ^ s) : ∀ l, x * ms s l < 2 ^ (s * 2 ^ l) ∧
    ∀ q, (x * ms s l).testBit q = (decide (q < s * 2 ^ l) && x.testBit (q % s))
  | 0 => by
    refine ⟨by simpa [ms] using hx, fun q => ?_⟩
    by_cases h : q < s
    · simp [ms, h, Nat.mod_eq_of_lt h]
    · simp [ms, h, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos (not_lt.1 h)))]
  | l + 1 => by
    obtain ⟨h1, h2⟩ := mul_ms s x hs hx l
    have hm : ms s l < 2 ^ (s * 2 ^ l) := Nat.lt_pow_two_of_testBit _ fun i hi => by
      by_contra h
      exact absurd ((ms_bit s hs l i).1 (by simpa using h)).1 (by omega)
    have e : x * ms s (l + 1) = 2 ^ (s * 2 ^ l) * (x * ms s l) + x * ms s l := by
      rw [ms, f1_eq, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]; ring
    rw [e, show s * 2 ^ (l + 1) = s * 2 ^ l + s * 2 ^ l by ring, pow_add]
    refine ⟨by nlinarith, fun q => ?_⟩
    rw [Nat.testBit_two_pow_mul_add _ h1, h2, h2]
    split
    · simp [*]; intro; omega
    · rw [Nat.sub_mul_mod (by omega)]
      congr 1
      simp only [decide_eq_decide]; omega

theorem cnt_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ n, (∀ i < n, (p i ↔ q i)) → Nat.count p n = Nat.count q n
  | 0, _ => by simp
  | n + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, cnt_congr n fun i hi => h i (hi.trans n.lt_succ_self),
      if_congr (h n n.lt_succ_self) rfl rfl]

theorem fld (t Z : ℕ) (ht : 0 < t) (hZ : ∀ q, Z.testBit q = true → t ∣ q) (n : ℕ) :
    Z / 2 ^ (t * n) % 2 ^ t = if Z.testBit (t * n) = true then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  rcases k with _ | k
  · split <;> simp_all
  · have : Z.testBit (k + 1 + t * n) = true → ¬ k + 1 < t := fun h hk =>
      absurd (Nat.le_of_dvd k.succ_pos ((Nat.dvd_add_left (dvd_mul_right t n)).1 (hZ _ h)))
        (by omega)
    have r : (if Z.testBit (t * n) = true then 1 else 0 : ℕ).testBit (k + 1) = false := by
      split <;> simp [Nat.testBit_succ]
    rw [r]
    by_cases hk : k + 1 < t
    · rw [Bool.eq_false_iff.2 fun h => this h hk, Bool.and_false]
    · simp [hk]

theorem fsum (t Z : ℕ) (ht : 0 < t) (hZ : ∀ q, Z.testBit q = true → t ∣ q) :
    ∀ n, Z % 2 ^ (t * n) ≡ Nat.count (fun i => Z.testBit (t * i) = true) n [MOD 2 ^ t - 1]
  | 0 => by simp [Nat.mod_one]; rfl
  | n + 1 => by
    have h1 : 2 ^ (t * n) ≡ 1 [MOD 2 ^ t - 1] := by
      simpa [pow_mul] using (Nat.modEq_sub (Nat.one_le_two_pow (n := t))).pow n
    rw [Nat.mul_succ, pow_add, Nat.mod_mul, fld t Z ht hZ n, Nat.count_succ]
    have := (fsum t Z ht hZ n).add (h1.mul_right (if Z.testBit (t * n) = true then 1 else 0))
    rwa [one_mul] at this

/-- Number of set bits among the low `2 ^ L` bits of `x`. -/
def pc (L R M x : ℕ) : ℕ := (x * R &&& M) % (2 ^ (2 ^ L + 1) - 1)

theorem pc_eq (L x : ℕ) (hx : x < 2 ^ 2 ^ L) :
    pc L (ms (2 ^ L) L) (ms (2 ^ L + 1) L) x = Nat.count (fun i => x.testBit i = true) (2 ^ L) := by
  unfold pc
  generalize hs : 2 ^ L = s at *
  have s0 : 0 < s := hs ▸ Nat.two_pow_pos L
  have b : ∀ q, (x * ms s L &&& ms (s + 1) L).testBit q = true ↔
      (q < s * s ∧ x.testBit (q % s) = true) ∧ q < (s + 1) * s ∧ s + 1 ∣ q := fun q => by
    rw [Nat.testBit_and, Bool.and_eq_true, (mul_ms s x s0 hx L).2, ms_bit _ s.succ_pos, hs,
      Bool.and_eq_true, decide_eq_true_eq]
  have hZ := fun q h => ((b q).1 h).2.2
  have lt : x * ms s L &&& ms (s + 1) L < 2 ^ ((s + 1) * s) :=
    Nat.lt_pow_two_of_testBit _ fun i hi => by
      by_contra h
      exact absurd ((b i).1 (by simpa using h)).2.1 (by omega)
  have g := fsum (s + 1) _ s.succ_pos hZ s
  rw [Nat.mod_eq_of_lt lt, cnt_congr (q := fun i => x.testBit i = true) s fun i hi => by
    rw [b, show (s + 1) * i % s = i by rw [add_mul, one_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨by nlinarith, h⟩, by nlinarith, dvd_mul_right _ _⟩⟩] at g
  have := Nat.count_le (p := fun i => x.testBit i = true) (n := s)
  have := s.lt_two_pow_self
  exact Nat.mod_eq_of_modEq g (by rw [pow_succ]; omega)

/-- One sieve step: mark the multiples `d * (j + 2)` unless `d` is marked or `N < d * d`. -/
def sg (N d a : ℕ) : ℕ × ℕ :=
  (d + 1, if a.testBit d || decide (N < d * d) then a
    else a ||| ms d ((N / d).log2 + 1) <<< (2 * d))

def SI (N d a : ℕ) : Prop :=
  2 ≤ d ∧ (∀ i < 2, a.testBit i = true) ∧
  (∀ i, a.testBit i = true → i < 2 ∨ ∃ e j, 2 ≤ e ∧ i = e * (j + 2)) ∧
  ∀ p, p.Prime → p < d → p * p ≤ N → ∀ j, p * (j + 2) ≤ N → a.testBit (p * (j + 2)) = true

theorem sg_inv (N d a : ℕ) (h : SI N d a) : (sg N d a).1 = d + 1 ∧ SI N (d + 1) (sg N d a).2 := by
  obtain ⟨h2, h01, hs, hc⟩ := h
  refine ⟨rfl, by omega, ?_⟩
  unfold sg
  split
  · rename_i hsk
    refine ⟨h01, hs, fun p hp hpd hpN j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hpd with h | rfl
    · exact hc p hp h hpN j hj
    · rw [Bool.or_eq_true, decide_eq_true_eq] at hsk
      rcases hsk with h | h
      · rcases hs p h with h | ⟨e, j, he, rfl⟩
        · omega
        · exact absurd hp (Nat.not_prime_mul (by omega) (by omega))
      · omega
  · have hd : 0 < d := by omega
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ms_bit d hd]
    refine ⟨fun i hi => Or.inl (h01 i hi), ?_, fun p hp hpd hpN j hj => ?_⟩
    · rintro i (h | ⟨h0, -, c, hc⟩)
      · exact hs i h
      · exact Or.inr ⟨d, c, h2, by rw [mul_add]; omega⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hpd with h | rfl
      · exact Or.inl (hc p hp h hpN j hj)
      · have : j ≤ N / p := (Nat.le_div_iff_mul_le hd).2 (by nlinarith)
        have := (N / p).lt_log2_self
        exact Or.inr ⟨by nlinarith, by
          rw [show p * (j + 2) - 2 * p = p * j by rw [mul_add, mul_comm p 2]; omega]
          exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) hd, dvd_mul_right _ _⟩⟩

/-- Bit `i ≤ N` of `sv N l` is set exactly when `i` is prime. -/
def sv (N l : ℕ) : ℕ := (it (sg N) l 2 3).2 ^^^ (2 ^ (N + 1) - 1)

theorem sv_bit (N l : ℕ) (hN : N < (2 + 2 ^ l) * (2 + 2 ^ l)) (i : ℕ) (hi : i ≤ N) :
    (sv N l).testBit i = true ↔ i.Prime := by
  obtain ⟨-, h01, hs, hc⟩ := (it_inv (sg N) (SI N) (sg_inv N) l 2 3 ⟨le_rfl,
    fun i hi => by interval_cases i <;> rfl,
    fun i hi => Or.inl (by
      by_contra h
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos
        (not_lt.1 h)))] at hi
      cases hi),
    fun p hp h => absurd hp.two_le (by omega)⟩).2
  rw [sv, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [show i < N + 1 by omega, decide_true, Bool.xor_true, Bool.not_eq_true',
    ← Bool.not_eq_true]
  constructor
  · intro h
    by_contra hp
    refine h ?_
    by_cases h2 : i < 2
    · exact h01 i h2
    · have hm := Nat.minFac_prime (n := i) (by omega)
      have hq : i.minFac * i.minFac ≤ i := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hp
      obtain ⟨c, hc'⟩ := Nat.minFac_dvd i
      have : i.minFac ≤ c := by
        by_contra hlt
        have := Nat.minFac_le_of_dvd (n := i) (m := c) (by
          rcases c with _ | _ | c
          · omega
          · have e : i = i.minFac := by simpa using hc'
            exact (hp (by rw [e]; exact hm)).elim
          · omega) ⟨_, by rw [mul_comm]; exact hc'⟩
        omega
      have := hm.two_le
      obtain ⟨j, rfl⟩ : ∃ j, c = j + 2 := ⟨c - 2, by omega⟩
      rw [hc']
      exact hc _ hm (by
        by_contra hge
        exact absurd (Nat.mul_le_mul (not_lt.1 hge) (not_lt.1 hge)) (by omega))
        (by omega) j (by omega)
  · intro hp h
    rcases hs i h with h | ⟨e, j, he, rfl⟩
    · exact absurd hp.two_le (by omega)
    · exact Nat.not_prime_mul (by omega) (by omega) hp

theorem cnt0 {p : ℕ → Prop} [DecidablePred p] : ∀ n, (∀ i < n, ¬ p i) → Nat.count p n = 0
  | 0, _ => by simp
  | n + 1, h => by
    rw [Nat.count_succ, cnt0 n fun i hi => h i (hi.trans n.lt_succ_self), if_neg (h n n.lt_succ_self)]

/-- The primes in `(a, a + W]` are counted by `pc` on the corresponding window. -/
theorem win (N P : ℕ) (hP : ∀ i ≤ N, (P.testBit i = true ↔ i.Prime)) (L a W : ℕ)
    (hW : W ≤ 2 ^ L) (h : a + W ≤ N) : Nat.primeCounting (a + W) = Nat.primeCounting a +
      pc L (ms (2 ^ L) L) (ms (2 ^ L + 1) L) (P >>> (a + 1) % 2 ^ W) := by
  have b : ∀ i, (P >>> (a + 1) % 2 ^ W).testBit i = true ↔ i < W ∧ P.testBit (a + 1 + i) = true :=
    fun i => by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hW
  rw [pc_eq L _ (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos W))
    (Nat.pow_le_pow_right two_pos hW)), he, Nat.count_add,
    cnt0 e fun i _ hi => absurd ((b _).1 hi).1 (by omega),
    cnt_congr (q := fun i => (a + 1 + i).Prime) W fun i hi => by
      rw [b, hP _ (by omega)]; exact and_iff_right hi]
  simp only [Nat.primeCounting, Nat.primeCounting']
  rw [show a + W + 1 = a + 1 + W by ring, Nat.count_add]
  rfl

def rt : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | b + 1, c, a =>
    f1 (fun a' => rt b c a') (if (a + 2 ^ b) * (a + 2 ^ b + 1) ≤ c then a + 2 ^ b else a)

/-- Certifies that `c` lies strictly between two consecutive triangular numbers. -/
def nt (c : ℕ) : Bool :=
  f1 (fun r => r * (r + 1) < 2 * c && 2 * c < (r + 1) * (r + 2)) (rt 11 (2 * c) 0)

theorem nt_s (c : ℕ) (h : nt c = true) (t : ℕ) : c ≠ t * (t + 1) / 2 := by
  rw [nt, f1_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  generalize rt 11 (2 * c) 0 = r at h
  rintro rfl
  rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd] at h
  rcases le_or_gt t r with h' | h' <;> nlinarith [h.1, h.2]

/-- One window of the main loop; a failed check pushes the count above `10 ^ 9` for good. -/
def mg (chk : ℕ → Bool) (W K L R M P k c : ℕ) : ℕ × ℕ :=
  if K ≤ k then (k + 1, c) else
    f1 (fun c' => (k + 1, if chk c' then c' else c' + 10 ^ 9))
      (c + pc L R M (P >>> (W * k + 1) % 2 ^ W))

def J (chk : ℕ → Bool) (W K k c : ℕ) : Prop :=
  c < 10 ^ 9 → c = Nat.primeCounting (W * min k K) ∧
    ∀ j, 0 < j → j ≤ k → j ≤ K → chk (Nat.primeCounting (W * j)) = true

theorem mg_inv (chk : ℕ → Bool) (N P : ℕ) (hP : ∀ i ≤ N, (P.testBit i = true ↔ i.Prime))
    (L W K : ℕ) (hW : W ≤ 2 ^ L) (hK : W * K ≤ N) (k c : ℕ) (h : J chk W K k c) :
    (mg chk W K L (ms (2 ^ L) L) (ms (2 ^ L + 1) L) P k c).1 = k + 1 ∧
      J chk W K (k + 1) (mg chk W K L (ms (2 ^ L) L) (ms (2 ^ L + 1) L) P k c).2 := by
  unfold mg
  split
  · rename_i hk
    refine ⟨rfl, fun hc => ?_⟩
    obtain ⟨h1, h2⟩ := h hc
    rw [min_eq_right hk] at h1
    rw [min_eq_right (by omega)]
    exact ⟨h1, fun j h0 _ hj => h2 j h0 (by omega) hj⟩
  · rename_i hk
    rw [f1_eq]
    refine ⟨rfl, fun hc => ?_⟩
    have w := win N P hP L (W * k) W hW (by nlinarith)
    dsimp only at hc ⊢
    split at hc
    · rename_i hchk
      rw [if_pos hchk]
      obtain ⟨h1, h2⟩ := h (by omega)
      rw [min_eq_left (by omega)] at h1
      rw [min_eq_left (by omega), Nat.mul_succ, w, ← h1]
      refine ⟨rfl, fun j h0 hj hjK => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h | rfl
      · exact h2 j h0 (by omega) hjK
      · rw [Nat.mul_succ, w, ← h1]; exact hchk
    · omega

theorem c1 : f2 (fun R M => f1 (fun P => decide ((it (mg nt 1471 6152 11 R M P) 13 0 0).2 < 10 ^ 9))
    (sv (1471 * 6152) 12)) (ms (2 ^ 11) 11) (ms (2 ^ 11 + 1) 11) = true := by
  decide +kernel

theorem c2 : f2 (fun R M => f1 (fun P => decide ((it (mg (fun _ => true) 769 16 11 R M P) 4 0 0).2 = 1471))
    (sv 12304 7)) (ms (2 ^ 11) 11) (ms (2 ^ 11 + 1) 11) = true := by
  decide +kernel

theorem j0 (chk : ℕ → Bool) (W K : ℕ) : J chk W K 0 0 :=
  fun _ => ⟨by simp, fun j h0 hj => by omega⟩

end A237598

open A237598 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a237598.main) := fun h => by
  have a1 := c1
  have a2 := c2
  rw [f2_eq, f1_eq, decide_eq_true_eq] at a1 a2
  have b1 := (it_inv _ _ (mg_inv nt _ _ (sv_bit (1471 * 6152) 12 (by norm_num)) 11 1471 6152
    (by norm_num) le_rfl) 13 0 0 (j0 _ _ _)).2 a1
  have b2 := (it_inv _ _ (mg_inv (fun _ => true) _ _ (sv_bit 12304 7 (by norm_num)) 11 769 16
    (by norm_num) le_rfl) 4 0 0 (j0 _ _ _)).2 (by omega)
  obtain ⟨k, hk, hkp, t, ht⟩ := h.2 1471 (by norm_num)
  have : Nat.nth Nat.Prime 1470 < 12305 := Nat.nth_lt_of_lt_count (by
    have := b2.1
    simp only [Nat.primeCounting, Nat.primeCounting'] at this
    rw [a2] at this
    norm_num at this
    omega)
  have hk2 : k ≤ 6152 := by
    rw [prime, show 1471 - 1 = 1470 from rfl] at hkp
    omega
  exact nt_s _ (b1.2 k hk (by omega) hk2) t (by rwa [mul_comm] at ht)
