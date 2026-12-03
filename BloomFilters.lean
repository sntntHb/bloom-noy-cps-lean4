/-
  ARXC-30061: Provable Connections and Separations Between
  the Naor-Oved-Yogev (NOY) and Clayton-Patton-Shrimpton (CPS)
  Adversarial Bloom Filter Models.

  Pure Lean 4 v4.36.0 core (zero imports).
  Standard axioms only: [propext, Classical.choice, Quot.sound].
-/

namespace BloomFilters

/-! ## Section 1: Finite Sums, Binomial Coefficients, and Helper Arithmetic -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_nonneg (n : Nat) (f : Nat → Int)
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumRange n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_le (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i ≤ g i) : sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    omega

theorem sumRange_const (n : Nat) (c : Int) :
    sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk, Int.add_mul, Int.one_mul]

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, Int.add_mul]

theorem sumRange_split_last (m n : Nat) (hmn : m ≤ n) (f : Nat → Int) :
    sumRange n (fun i => if i < m then f i else 0) = sumRange m f := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm
    rfl
  | succ k ih =>
    simp only [sumRange]
    by_cases hmk : m ≤ k
    · have hlt : ¬ (k < m) := Nat.not_lt.mpr hmk
      simp [hlt, ih hmk]
    · have hkm : k < m := Nat.lt_of_not_ge hmk
      have hm : m = k + 1 := Nat.le_antisymm hmn hkm
      subst hm
      have h1 : sumRange k (fun i => if i < k + 1 then f i else 0) = sumRange k f := by
        apply sumRange_congr
        intro i hi
        have hik : i < k + 1 := Nat.lt_succ_of_lt hi
        simp [hik]
      rw [h1]
      have hk : k < k + 1 := Nat.lt_succ_self k
      simp [hk, sumRange]

theorem sumRange_add_split (m k : Nat) (f : Nat → Int) :
    sumRange (m + k) f = sumRange m f + sumRange k (fun i => f (m + i)) := by
  induction k with
  | zero => simp [sumRange]
  | succ k' ih =>
    rw [← Nat.add_assoc, sumRange_succ, sumRange_succ, ih, Int.add_assoc]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    induction n with
    | zero => rfl
    | succ k ih => simp only [sumRange]; rw [← ih]; rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem sumRange_indicator_lt (n w : Nat) (hw : w ≤ n) (c : Int) :
    sumRange n (fun i => if i < w then c else 0) = (w : Int) * c := by
  rw [sumRange_split_last w n hw (fun _ => c)]
  exact sumRange_const w c

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def binomTailNum (tau a d q : Nat) : Nat :=
  (sumRange (q + 1) (fun k =>
    if tau ≤ k then ((choose q k * a ^ k * (d - a) ^ (q - k) : Nat) : Int) else 0)).toNat

/-! ## Section 2: Backward DP Potential `phi` and Telescoping Lemma -/

def phi (tau a d : Nat) : Nat → Nat → Nat
  | 0, s => if tau ≤ s then 1 else 0
  | rem + 1, s => a * phi tau a d rem (s + 1) + (d - a) * phi tau a d rem s

theorem phi_le_pow (tau a d : Nat) (had : a ≤ d) (rem s : Nat) :
    phi tau a d rem s ≤ d ^ rem := by
  induction rem generalizing s with
  | zero =>
    simp only [phi, Nat.pow_zero]
    split <;> omega
  | succ r ih =>
    simp only [phi, Nat.pow_succ]
    have h1 := ih (s + 1)
    have h2 := ih s
    have hmul1 : a * phi tau a d r (s + 1) ≤ a * d ^ r := Nat.mul_le_mul_left a h1
    have hmul2 : (d - a) * phi tau a d r s ≤ (d - a) * d ^ r := Nat.mul_le_mul_left (d - a) h2
    have hsum : a * d ^ r + (d - a) * d ^ r = d ^ r * d := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' had, Nat.mul_comm]
    omega

theorem phi_mono (tau a d rem s : Nat) :
    phi tau a d rem s ≤ phi tau a d rem (s + 1) := by
  induction rem generalizing s with
  | zero =>
    simp only [phi]
    split <;> split <;> omega
  | succ r ih =>
    simp only [phi]
    have h1 := Nat.mul_le_mul_left a (ih (s + 1))
    have h2 := Nat.mul_le_mul_left (d - a) (ih s)
    omega

theorem phi_sat (tau a d : Nat) (had : a ≤ d) (rem s : Nat) (hs : tau ≤ s) :
    phi tau a d rem s = d ^ rem := by
  induction rem generalizing s with
  | zero =>
    simp [phi, hs]
  | succ r ih =>
    simp only [phi, Nat.pow_succ]
    have h1 := ih (s + 1) (Nat.le_succ_of_le hs)
    have h2 := ih s hs
    rw [h1, h2, ← Nat.add_mul, Nat.add_sub_cancel' had, Nat.mul_comm]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [choose, ih]
    have hgt : ∀ m j, m < j → choose m j = 0 := by
      intro m
      induction m with
      | zero =>
        intro j hj
        cases j with
        | zero => omega
        | succ _ => rfl
      | succ m' ihm =>
        intro j hj
        cases j with
        | zero => omega
        | succ j' =>
          simp only [choose]
          rw [ihm j' (by omega), ihm (j' + 1) (by omega)]
    rw [hgt k (k + 1) (Nat.lt_succ_self k)]

theorem choose_gt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [choose]
      rw [ih j (by omega), ih (j + 1) (by omega)]

def binomTerm (tau a d n s k : Nat) : Int :=
  if tau ≤ s + k then ((choose n k * a ^ k * (d - a) ^ (n - k) : Nat) : Int) else 0

theorem phi_eq_binom_sum (tau a d rem s : Nat) :
    (phi tau a d rem s : Int) = sumRange (rem + 1) (binomTerm tau a d rem s) := by
  induction rem generalizing s with
  | zero =>
    simp only [phi, sumRange, binomTerm, choose, Nat.pow_zero, Nat.sub_zero, Nat.mul_one,
      Nat.add_zero]
    split <;> simp
  | succ r ih =>
    have h1 := ih (s + 1)
    have h2 := ih s
    have hphi : (phi tau a d (r + 1) s : Int) =
        (a : Int) * (phi tau a d r (s + 1) : Int) +
        ((d - a : Nat) : Int) * (phi tau a d r s : Int) := by
      simp only [phi]
      omega
    rw [hphi, h1, h2, ← sumRange_mul_left, ← sumRange_mul_left]
    -- Rewrite Term 1 shifted: a * binomTerm r (s+1) k = term1 (k+1)
    let f1 : Nat → Int := fun j =>
      match j with
      | 0 => 0
      | k + 1 => if tau ≤ s + (k + 1) then
          ((choose r k * a ^ (k + 1) * (d - a) ^ (r + 1 - (k + 1)) : Nat) : Int) else 0
    let f2 : Nat → Int := fun j =>
      if j ≤ r then
        (if tau ≤ s + j then
          ((choose r j * a ^ j * (d - a) ^ (r + 1 - j) : Nat) : Int) else 0)
      else 0
    have hterm1 : sumRange (r + 1) (fun k => (a : Int) * binomTerm tau a d r (s + 1) k) =
        sumRange (r + 2) (fun j => f1 j) := by
      have hshift : ∀ m, sumRange m (fun k => (a : Int) * binomTerm tau a d r (s + 1) k) =
          sumRange (m + 1) f1 := by
        intro m
        induction m with
        | zero => simp [sumRange, f1]
        | succ k ihk =>
          simp only [sumRange]
          have hitem : (a : Int) * binomTerm tau a d r (s + 1) k = f1 (k + 1) := by
            simp only [binomTerm, f1]
            have hidx : s + 1 + k = s + (k + 1) := by omega
            rw [hidx]
            split
            · have hpow : a * (choose r k * a ^ k * (d - a) ^ (r - k)) =
                  choose r k * a ^ (k + 1) * (d - a) ^ (r + 1 - (k + 1)) := by
                have hsub : r + 1 - (k + 1) = r - k := by omega
                rw [hsub, Nat.pow_succ]
                ac_rfl
              have hcast : ((a : Int) * ((choose r k * a ^ k * (d - a) ^ (r - k) : Nat) : Int)) =
                  ((choose r k * a ^ (k + 1) * (d - a) ^ (r + 1 - (k + 1)) : Nat) : Int) := by
                rw [← hpow]
                simp [Int.natCast_mul]
              exact hcast
            · simp
          rw [ihk, hitem]; rfl
      exact hshift (r + 1)
    have hterm2 : sumRange (r + 1) (fun k => ((d - a : Nat) : Int) * binomTerm tau a d r s k) =
        sumRange (r + 2) f2 := by
      have hhead : sumRange (r + 1) (fun k => ((d - a : Nat) : Int) * binomTerm tau a d r s k) =
          sumRange (r + 1) f2 := by
        apply sumRange_congr
        intro k hk
        have hkr : k ≤ r := by omega
        simp only [binomTerm, f2, hkr, ↓reduceIte]
        split
        · have hpow : (d - a) * (choose r k * a ^ k * (d - a) ^ (r - k)) =
              choose r k * a ^ k * (d - a) ^ (r + 1 - k) := by
            have hsub : r + 1 - k = (r - k) + 1 := by omega
            rw [hsub, Nat.pow_succ]
            ac_rfl
          have hcast : (((d - a : Nat) : Int) * ((choose r k * a ^ k * (d - a) ^ (r - k) : Nat) : Int)) =
              ((choose r k * a ^ k * (d - a) ^ (r + 1 - k) : Nat) : Int) := by
            rw [← hpow]
            simp [Int.natCast_mul]
          exact hcast
        · simp
      have hlast : f2 (r + 1) = 0 := by
        have hnot : ¬ (r + 1 ≤ r) := by omega
        simp [f2, hnot]
      rw [hhead]
      change sumRange (r + 1) f2 = sumRange (r + 1) f2 + f2 (r + 1)
      rw [hlast, Int.add_zero]
    rw [hterm1, hterm2, ← sumRange_add]
    apply sumRange_congr
    intro j hj
    cases j with
    | zero =>
      simp only [f1, f2, Nat.zero_le, ↓reduceIte, Int.zero_add, binomTerm, choose]
    | succ k =>
      simp only [f1, f2, binomTerm]
      by_cases hkr : k + 1 ≤ r
      · simp only [hkr, ↓reduceIte, choose]
        split
        · have hdist : choose r k * a ^ (k + 1) * (d - a) ^ (r + 1 - (k + 1)) +
              choose r (k + 1) * a ^ (k + 1) * (d - a) ^ (r + 1 - (k + 1)) =
              (choose r k + choose r (k + 1)) * a ^ (k + 1) * (d - a) ^ (r + 1 - (k + 1)) := by
            rw [← Nat.add_mul, ← Nat.add_mul]
          omega
        · simp
      · have hk_eq : k = r := by omega
        subst hk_eq
        have hnot : ¬ (k + 1 ≤ k) := by omega
        simp only [hnot, ↓reduceIte, Int.add_zero, choose_self, Nat.sub_self, Nat.pow_zero,
          Nat.mul_one]

theorem phi_zero_eq_binomTail (tau a d q : Nat) :
    phi tau a d q 0 = binomTailNum tau a d q := by
  have h := phi_eq_binom_sum tau a d q 0
  have hnn : 0 ≤ sumRange (q + 1) (binomTerm tau a d q 0) := by
    apply sumRange_nonneg
    intro k _
    simp only [binomTerm]
    split <;> omega
  simp only [binomTailNum]
  have heq : (sumRange (q + 1) (fun k =>
      if tau ≤ k then ((choose q k * a ^ k * (d - a) ^ (q - k) : Nat) : Int) else 0)) =
      (phi tau a d q 0 : Int) := by
    rw [h]
    apply sumRange_congr
    intro k _
    simp [binomTerm, Nat.zero_add]
  rw [heq]
  omega

def delta (tau a d rem s : Nat) : Nat :=
  phi tau a d rem (s + 1) - phi tau a d rem s

theorem delta_le_pow (tau a d : Nat) (had : a ≤ d) (rem s : Nat) :
    delta tau a d rem s ≤ d ^ rem := by
  have hle := phi_le_pow tau a d had rem (s + 1)
  simp only [delta]
  omega

def boolNat (b : Bool) : Nat := if b then 1 else 0

def bpCoeff (a d : Nat) (b : Bool) : Int :=
  if b then ((d : Int) - (a : Int)) else -((a : Int))

theorem phi_step_identity (tau a d : Nat) (had : a ≤ d) (rem s : Nat) (y : Bool) :
    (phi tau a d rem (s + boolNat y) : Int) * (d : Int) - (phi tau a d (rem + 1) s : Int) =
    (delta tau a d rem s : Int) * bpCoeff a d y := by
  have hmono := phi_mono tau a d rem s
  have hda : ((d - a : Nat) : Int) = (d : Int) - (a : Int) := by omega
  have hdelta : (delta tau a d rem s : Int) =
      (phi tau a d rem (s + 1) : Int) - (phi tau a d rem s : Int) := by
    simp only [delta]
    omega
  have hphi_succ : (phi tau a d (rem + 1) s : Int) =
      (a : Int) * (phi tau a d rem (s + 1) : Int) +
      ((d : Int) - (a : Int)) * (phi tau a d rem s : Int) := by
    simp only [phi]
    have hm : ((d - a) * phi tau a d rem s : Nat) = (d - a) * phi tau a d rem s := rfl
    have hcast1 : (((a * phi tau a d rem (s + 1) + (d - a) * phi tau a d rem s : Nat)) : Int) =
        (a : Int) * (phi tau a d rem (s + 1) : Int) + ((d - a : Nat) : Int) * (phi tau a d rem s : Int) := by
      simp [Int.natCast_add, Int.natCast_mul]
    rw [hcast1, hda]
  cases y with
  | false =>
    simp only [boolNat, bpCoeff, hdelta, hphi_succ]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Int.sub_mul, Int.mul_neg, Int.sub_mul]
    rw [Int.mul_comm (phi tau a d rem s : Int) (d : Int)]
    rw [Int.mul_comm (phi tau a d rem (s + 1) : Int) (a : Int)]
    rw [Int.mul_comm (phi tau a d rem s : Int) (a : Int)]
    omega
  | true =>
    simp only [boolNat, bpCoeff, hdelta, hphi_succ]
    simp only [↓reduceIte]
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm (phi tau a d rem (s + 1) : Int) (d : Int)]
    rw [Int.mul_comm (phi tau a d rem (s + 1) : Int) (a : Int)]
    rw [Int.mul_comm (phi tau a d rem s : Int) (d : Int)]
    rw [Int.mul_comm (phi tau a d rem s : Int) (a : Int)]
    omega

def psi (tau a d q i s : Nat) : Int :=
  (phi tau a d (q - i) s : Int) * ((d : Int) ^ i)

def stepWeight (tau a d q i s : Nat) : Nat :=
  delta tau a d (q - (i + 1)) s * d ^ i

theorem stepWeight_le_pow (tau a d q i s : Nat) (had : a ≤ d) (hi : i < q) :
    stepWeight tau a d q i s ≤ d ^ (q - 1) := by
  simp only [stepWeight]
  have h1 := delta_le_pow tau a d had (q - (i + 1)) s
  have hmul : delta tau a d (q - (i + 1)) s * d ^ i ≤ d ^ (q - (i + 1)) * d ^ i :=
    Nat.mul_le_mul_right (d ^ i) h1
  have hexp : q - (i + 1) + i = q - 1 := by omega
  rw [← Nat.pow_add, hexp] at hmul
  exact hmul

theorem psi_step_identity (tau a d q i s : Nat) (had : a ≤ d) (hi : i < q) (y : Bool) :
    psi tau a d q (i + 1) (s + boolNat y) - psi tau a d q i s =
    (stepWeight tau a d q i s : Int) * bpCoeff a d y := by
  have hrem : q - i = (q - (i + 1)) + 1 := by omega
  have hcore := phi_step_identity tau a d had (q - (i + 1)) s y
  simp only [psi, stepWeight]
  rw [hrem]
  have hpow : ((d : Int) ^ (i + 1)) = (d : Int) * ((d : Int) ^ i) := by
    rw [Int.pow_succ, Int.mul_comm]
  rw [hpow]
  have hmul :
      ((phi tau a d (q - (i + 1)) (s + boolNat y) : Int) * ((d : Int) * (d : Int) ^ i) -
        (phi tau a d (q - (i + 1) + 1) s : Int) * (d : Int) ^ i) =
      ((phi tau a d (q - (i + 1)) (s + boolNat y) : Int) * (d : Int) -
        (phi tau a d (q - (i + 1) + 1) s : Int)) * (d : Int) ^ i := by
    rw [← Int.mul_assoc, Int.sub_mul]
  rw [hmul, hcore]
  have hcast : ((delta tau a d (q - (i + 1)) s * d ^ i : Nat) : Int) =
      (delta tau a d (q - (i + 1)) s : Int) * ((d : Int) ^ i) := by
    simp [Int.natCast_mul]
  rw [hcast, Int.mul_assoc, Int.mul_comm (bpCoeff a d y) ((d : Int) ^ i), ← Int.mul_assoc]

def prefixSum (ys : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => prefixSum ys i + boolNat (ys i)

theorem stopping_time_telescoping (tau a d q m : Nat) (had : a ≤ d) (hm : m ≤ q)
    (ys : Nat → Bool) :
    (if tau ≤ prefixSum ys m then ((d : Int) ^ q) else 0) - (phi tau a d q 0 : Int) ≤
    sumRange m (fun i => (stepWeight tau a d q i (prefixSum ys i) : Int) * bpCoeff a d (ys i)) := by
  have htel : ∀ k, k ≤ q →
      psi tau a d q k (prefixSum ys k) - psi tau a d q 0 0 =
      sumRange k (fun i => (stepWeight tau a d q i (prefixSum ys i) : Int) * bpCoeff a d (ys i)) := by
    intro k hk
    induction k with
    | zero =>
      simp [sumRange, prefixSum]
    | succ j ih =>
      have hj : j ≤ q := Nat.le_of_lt hk
      have hstep := psi_step_identity tau a d q j (prefixSum ys j) had hk (ys j)
      simp only [sumRange, prefixSum]
      rw [← ih hj, ← hstep]
      omega
  have hqm := htel m hm
  have hpsi0 : psi tau a d q 0 0 = (phi tau a d q 0 : Int) := by
    simp [psi]
  have hbound : (if tau ≤ prefixSum ys m then ((d : Int) ^ q) else 0) ≤
      psi tau a d q m (prefixSum ys m) := by
    split
    · rename_i hge
      have hsat := phi_sat tau a d had (q - m) (prefixSum ys m) hge
      simp only [psi, hsat]
      have hpow : ((d ^ (q - m) : Nat) : Int) * (d : Int) ^ m = (d : Int) ^ q := by
        have hexp : q - m + m = q := by omega
        have hnat : d ^ (q - m) * d ^ m = d ^ q := by
          rw [← Nat.pow_add, hexp]
        have hcast : ((d ^ (q - m) * d ^ m : Nat) : Int) = ((d ^ q : Nat) : Int) := by rw [hnat]
        simpa [Int.natCast_mul, Int.natCast_pow] using hcast
      exact Int.le_of_eq hpow.symm
    · simp only [psi]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (Int.natCast_nonneg _))
  omega

/-! ## Section 3: Formal Bloom Filter Model, Adaptive Query Trees, and NOY / CPS Games -/

structure BloomFilter (U State : Type) where
  nCoins : Nat
  nCoins_pos : 0 < nCoins
  setup : List U → Nat → State
  query : State → U → Bool

def BFCompleteness {U State : Type} (bf : BloomFilter U State) (n : Nat) : Prop :=
  ∀ S c, S.length = n → c < bf.nCoins → ∀ x, x ∈ S → bf.query (bf.setup S c) x = true

def BFSoundness {U State : Type} (bf : BloomFilter U State) (n a d : Nat) : Prop :=
  ∀ S x, S.length = n → x ∉ S →
    sumRange bf.nCoins (fun c => if bf.query (bf.setup S c) x then 1 else 0) * (d : Int) ≤
      (bf.nCoins : Int) * (a : Int)

inductive QueryTree (U Out : Type) where
  | done : Out → QueryTree U Out
  | ask : U → (Bool → QueryTree U Out) → QueryTree U Out

def evalTree {U Out : Type} (f : U → Bool) : QueryTree U Out → Out
  | .done out => out
  | .ask x next => evalTree f (next (f x))

def queriedElems {U Out : Type} (f : U → Bool) : QueryTree U Out → List U
  | .done _ => []
  | .ask x next => x :: queriedElems f (next (f x))

def treeDepth {U Out : Type} : QueryTree U Out → Nat
  | .done _ => 0
  | .ask _ next => 1 + max (treeDepth (next false)) (treeDepth (next true))

def ValidABTree {U : Type} (S : List U) (t : QueryTree U U) : Prop :=
  ∀ f, let xStar := evalTree f t; xStar ∉ S ∧ xStar ∉ queriedElems f t

def ValidBPTree {U : Type} (S : List U) (t : QueryTree U (Bool × U)) : Prop :=
  ∀ f, let res := evalTree f t; res.2 ∉ S ∧ res.2 ∉ queriedElems f t

def abWin {U State : Type} (bf : BloomFilter U State) (S : List U)
    (t : QueryTree U U) (c : Nat) : Bool :=
  let M := bf.setup S c
  bf.query M (evalTree (bf.query M) t)

def bpProfitScaled (a d : Nat) (bet outcome : Bool) : Int :=
  if bet then bpCoeff a d outcome else 0

def bpTreeProfit {U State : Type} (bf : BloomFilter U State) (S : List U)
    (a d : Nat) (t : QueryTree U (Bool × U)) (c : Nat) : Int :=
  let M := bf.setup S c
  let res := evalTree (bf.query M) t
  bpProfitScaled a d res.1 (bf.query M res.2)

def lookupCache {U : Type} [DecidableEq U] (x : U) : List (U × Bool) → Option Bool
  | [] => none
  | (k, v) :: rest => if x = k then some v else lookupCache x rest

def extractNonMemLog {U : Type} [DecidableEq U] (S : List U) (f : U → Bool)
    (cache : List (U × Bool)) : QueryTree U Unit → List (U × Bool)
  | .done () => []
  | .ask x next =>
    if x ∈ S then
      extractNonMemLog S f cache (next true)
    else
      match lookupCache x cache with
      | some b => extractNonMemLog S f cache (next b)
      | none =>
        let y := f x
        (x, y) :: extractNonMemLog S f ((x, y) :: cache) (next y)

def countTruePairs {U : Type} : List (U × Bool) → Nat
  | [] => 0
  | (_, true) :: rest => 1 + countTruePairs rest
  | (_, false) :: rest => countTruePairs rest

def cpsFPs {U State : Type} [DecidableEq U] (bf : BloomFilter U State)
    (S : List U) (t : QueryTree U Unit) (c : Nat) : Nat :=
  countTruePairs (extractNonMemLog S (bf.query (bf.setup S c)) [] t)

def cpsWin {U State : Type} [DecidableEq U] (bf : BloomFilter U State)
    (S : List U) (t : QueryTree U Unit) (tau c : Nat) : Bool :=
  decide (tau ≤ cpsFPs bf S t c)

/-! ## Section 4: Theorem 1 — BP-Test Resilience Implies Exact Binomial-Tail CPS Resilience -/

structure FreshOracle (U : Type) (bound : Nat) where
  fresh : List U → U
  fresh_not_mem : ∀ L, L.length ≤ bound → fresh L ∉ L

def cpsToBPAux {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (tau a d step r : Nat) :
    List (U × Bool) → Nat → Nat → QueryTree U Unit → QueryTree U (Bool × U)
  | cache, _fpCount, _k, .done () =>
    .done (false, fo.fresh (S ++ cache.map Prod.fst))
  | cache, fpCount, k, .ask x next =>
    if x ∈ S then
      cpsToBPAux S q fo tau a d step r cache fpCount k (next true)
    else
      match lookupCache x cache with
      | some b =>
        cpsToBPAux S q fo tau a d step r cache fpCount k (next b)
      | none =>
        if k = step then
          let w := stepWeight tau a d q step fpCount
          .done (decide (r < w), x)
        else
          .ask x (fun y =>
            cpsToBPAux S q fo tau a d step r ((x, y) :: cache) (fpCount + boolNat y) (k + 1) (next y))

def cpsToBP {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (tau a d step r : Nat)
    (t : QueryTree U Unit) : QueryTree U (Bool × U) :=
  cpsToBPAux S q fo tau a d step r [] 0 0 t

theorem lookupCache_some_mem {U : Type} [DecidableEq U] (x : U) (cache : List (U × Bool)) (b : Bool)
    (h : lookupCache x cache = some b) : x ∈ cache.map Prod.fst := by
  induction cache with
  | nil => simp [lookupCache] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [lookupCache] at h
    by_cases hxk : x = k
    · subst hxk
      simp
    · simp only [hxk, ↓reduceIte] at h
      simp [ih h]

theorem lookupCache_none_not_mem {U : Type} [DecidableEq U] (x : U) (cache : List (U × Bool))
    (h : lookupCache x cache = none) : x ∉ cache.map Prod.fst := by
  induction cache with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [lookupCache] at h
    by_cases hxk : x = k
    · simp [hxk] at h
    · simp only [hxk, ↓reduceIte] at h
      simp [hxk, ih h]

theorem cpsToBP_valid_aux {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (tau a d step r : Nat)
    (hstep : step < q)
    (cache : List (U × Bool)) (fpCount k : Nat) (hk : k ≤ step)
    (hcache_len : cache.length = k)
    (hcache_notS : ∀ z, z ∈ cache.map Prod.fst → z ∉ S)
    (t : QueryTree U Unit) (f : U → Bool) :
    let res := evalTree f (cpsToBPAux S q fo tau a d step r cache fpCount k t)
    res.2 ∉ S ∧ res.2 ∉ cache.map Prod.fst ∧
      res.2 ∉ queriedElems f (cpsToBPAux S q fo tau a d step r cache fpCount k t) := by
  induction t generalizing cache fpCount k with
  | done u =>
    cases u
    simp only [cpsToBPAux, evalTree, queriedElems]
    have hlen : (S ++ cache.map Prod.fst).length ≤ S.length + q := by
      simp only [List.length_append, List.length_map, hcache_len]
      omega
    have hfresh := fo.fresh_not_mem (S ++ cache.map Prod.fst) hlen
    simp only [List.mem_append, not_or] at hfresh
    exact ⟨hfresh.1, hfresh.2, by simp⟩
  | ask x next ih =>
    simp only [cpsToBPAux]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      exact ih true cache fpCount k hk hcache_len hcache_notS
    · simp only [hxS, ↓reduceIte]
      cases hlook : lookupCache x cache with
      | some b =>
        exact ih b cache fpCount k hk hcache_len hcache_notS
      | none =>
        have hxCache : x ∉ cache.map Prod.fst := lookupCache_none_not_mem x cache hlook
        by_cases hks : k = step
        · simp only [hks, ↓reduceIte, evalTree, queriedElems]
          exact ⟨hxS, hxCache, by simp⟩
        · simp only [hks, ↓reduceIte, evalTree, queriedElems]
          have hk1 : k + 1 ≤ step := by omega
          have hlen1 : ((x, f x) :: cache).length = k + 1 := by simp [hcache_len]
          have hnotS1 : ∀ z, z ∈ ((x, f x) :: cache).map Prod.fst → z ∉ S := by
            intro z hz
            simp only [List.map_cons, List.mem_cons] at hz
            rcases hz with rfl | hzl
            · exact hxS
            · exact hcache_notS z hzl
          have hrec := ih (f x) ((x, f x) :: cache) (fpCount + boolNat (f x)) (k + 1) hk1 hlen1 hnotS1
          refine ⟨hrec.1, ?_, ?_⟩
          · intro hmem
            apply hrec.2.1
            simp only [List.map_cons, List.mem_cons]
            exact Or.inr hmem
          · simp only [List.mem_cons, not_or]
            refine ⟨?_, hrec.2.2⟩
            intro hxeq
            apply hrec.2.1
            simp only [List.map_cons, List.mem_cons]
            exact Or.inl hxeq

theorem cpsToBP_valid {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (tau a d step r : Nat)
    (hstep : step < q) (t : QueryTree U Unit) :
    ValidBPTree S (cpsToBP S q fo tau a d step r t) := by
  intro f
  have h := cpsToBP_valid_aux S q fo tau a d step r hstep [] 0 0 (Nat.zero_le _) rfl
    (fun z hz => by simp at hz) t f
  exact ⟨h.1, h.2.2⟩

theorem cpsToBP_depth_aux {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (tau a d step r : Nat)
    (cache : List (U × Bool)) (fpCount k : Nat) (hk : k ≤ step)
    (t : QueryTree U Unit) :
    treeDepth (cpsToBPAux S q fo tau a d step r cache fpCount k t) ≤ step - k := by
  induction t generalizing cache fpCount k with
  | done u =>
    cases u
    simp [cpsToBPAux, treeDepth]
  | ask x next ih =>
    simp only [cpsToBPAux]
    split
    · exact ih true cache fpCount k hk
    · cases hlook : lookupCache x cache with
      | some b => exact ih b cache fpCount k hk
      | none =>
        by_cases hks : k = step
        · simp [hks, treeDepth]
        · simp only [hks, ↓reduceIte, treeDepth]
          have hk1 : k + 1 ≤ step := by omega
          have h0 := ih false ((x, false) :: cache) (fpCount + boolNat false) (k + 1) hk1
          have h1 := ih true ((x, true) :: cache) (fpCount + boolNat true) (k + 1) hk1
          omega

theorem cpsToBP_depth {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (tau a d step r : Nat)
    (t : QueryTree U Unit) :
    treeDepth (cpsToBP S q fo tau a d step r t) ≤ step := by
  simpa [cpsToBP] using cpsToBP_depth_aux S q fo tau a d step r [] 0 0 (Nat.zero_le _) t

def logElemAt {U : Type} (log : List (U × Bool)) (i : Nat) : Option (U × Bool) :=
  match log, i with
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: tl, n + 1 => logElemAt tl n

def logBoolAt {U : Type} (log : List (U × Bool)) (i : Nat) : Bool :=
  match logElemAt log i with
  | some p => p.2
  | none => false

theorem extractNonMemLog_eq_aux {U : Type} [DecidableEq U] (S : List U) (f : U → Bool)
    (_hfS : ∀ x ∈ S, f x = true)
    (cache : List (U × Bool))
    (hcache : ∀ z b, lookupCache z cache = some b → f z = b)
    (fpCount k : Nat) (step r : Nat) (hk : k ≤ step) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (tau a d : Nat) (t : QueryTree U Unit) :
    let log := extractNonMemLog S f cache t
    let res := evalTree f (cpsToBPAux S q fo tau a d step r cache fpCount k t)
    (step - k < log.length →
      ∃ p, logElemAt log (step - k) = some p ∧
        res = (decide (r < stepWeight tau a d q step (fpCount + countTruePairs (log.take (step - k)))), p.1) ∧
        f p.1 = p.2) ∧
    (log.length ≤ step - k → res.1 = false) := by
  induction t generalizing cache fpCount k with
  | done u =>
    cases u
    simp only [extractNonMemLog, cpsToBPAux, evalTree, List.length_nil]
    constructor
    · intro hlt; omega
    · intro _; trivial
  | ask x next ih =>
    simp only [extractNonMemLog, cpsToBPAux]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      exact ih true cache hcache fpCount k hk
    · simp only [hxS, ↓reduceIte]
      cases hlook : lookupCache x cache with
      | some b =>
        exact ih b cache hcache fpCount k hk
      | none =>
        have hcache' : ∀ z b, lookupCache z ((x, f x) :: cache) = some b → f z = b := by
          intro z b hzb
          simp only [lookupCache] at hzb
          by_cases hzx : z = x
          · subst hzx
            simp only [↓reduceIte, Option.some.injEq] at hzb
            exact hzb
          · simp only [hzx, ↓reduceIte] at hzb
            exact hcache z b hzb
        by_cases hks : k = step
        · subst hks
          simp only [↓reduceIte, evalTree, List.length_cons, Nat.sub_self]
          constructor
          · intro _
            exact ⟨(x, f x), rfl, by simp [List.take_zero, countTruePairs], rfl⟩
          · intro hle
            omega
        · simp only [hks, ↓reduceIte, evalTree]
          have hk1 : k + 1 ≤ step := by omega
          have hrec := ih (f x) ((x, f x) :: cache) hcache' (fpCount + boolNat (f x)) (k + 1) hk1
          have hsub : step - k = (step - (k + 1)) + 1 := by omega
          constructor
          · intro hlt
            simp only [List.length_cons] at hlt
            have hlt' : step - (k + 1) < (extractNonMemLog S f ((x, f x) :: cache) (next (f x))).length := by omega
            rcases hrec.1 hlt' with ⟨p, hp_elem, hp_res, hp_f⟩
            refine ⟨p, ?_, ?_, hp_f⟩
            · rw [hsub]
              exact hp_elem
            · have htake : countTruePairs (List.take (step - k) ((x, f x) :: extractNonMemLog S f ((x, f x) :: cache) (next (f x)))) =
                  boolNat (f x) + countTruePairs (List.take (step - (k + 1)) (extractNonMemLog S f ((x, f x) :: cache) (next (f x)))) := by
                rw [hsub]
                simp only [List.take_succ_cons]
                cases f x <;> simp [countTruePairs, boolNat] <;> omega
              rw [htake]
              have hassoc : fpCount + (boolNat (f x) + countTruePairs (List.take (step - (k + 1))
                  (extractNonMemLog S f ((x, f x) :: cache) (next (f x))))) =
                  fpCount + boolNat (f x) + countTruePairs (List.take (step - (k + 1))
                  (extractNonMemLog S f ((x, f x) :: cache) (next (f x)))) := by omega
              rw [hassoc]
              exact hp_res
          · intro hle
            simp only [List.length_cons] at hle
            have hle' : (extractNonMemLog S f ((x, f x) :: cache) (next (f x))).length ≤ step - (k + 1) := by omega
            exact hrec.2 hle'

theorem prefixSum_cons {U : Type} (hd : U × Bool) (tl : List (U × Bool)) (k : Nat) :
    prefixSum (logBoolAt (hd :: tl)) (k + 1) =
    boolNat hd.2 + prefixSum (logBoolAt tl) k := by
  induction k with
  | zero =>
    simp [prefixSum, logBoolAt, logElemAt]
  | succ m ih =>
    simp only [prefixSum] at ih ⊢
    rw [ih]
    have hget : logBoolAt (hd :: tl) (m + 1) = logBoolAt tl m := rfl
    rw [hget]
    omega

theorem countTruePairs_take_eq_prefixSum {U : Type} (log : List (U × Bool)) (i : Nat) :
    countTruePairs (log.take i) = prefixSum (logBoolAt log) i := by
  induction i generalizing log with
  | zero => simp [prefixSum, countTruePairs]
  | succ k ih =>
    cases log with
    | nil =>
      simp only [List.take_nil, countTruePairs]
      have h0 := ih []
      simp only [List.take_nil, countTruePairs] at h0
      simp only [prefixSum, ← h0, logBoolAt, logElemAt]
      rfl
    | cons hd tl =>
      simp only [List.take_succ_cons]
      rw [prefixSum_cons]
      have htl := ih tl
      rw [← htl]
      rcases hd with ⟨k1, b1⟩
      cases b1 <;> simp [countTruePairs, boolNat] <;> omega

theorem countTruePairs_eq_prefixSum {U : Type} (log : List (U × Bool)) :
    countTruePairs log = prefixSum (logBoolAt log) log.length := by
  have h := countTruePairs_take_eq_prefixSum log log.length
  simpa [List.take_length] using h

theorem bp_implies_cps_per_coin {U State : Type} [DecidableEq U]
    (bf : BloomFilter U State) (n a d q tau : Nat)
    (had : a ≤ d) (S : List U) (hS : S.length = n)
    (hcomp : BFCompleteness bf n)
    (fo : FreshOracle U (S.length + q))
    (t : QueryTree U Unit) (c : Nat) (hc : c < bf.nCoins)
    (hm : (extractNonMemLog S (bf.query (bf.setup S c)) [] t).length ≤ q) :
    (if cpsWin bf S t tau c then ((d : Int) ^ q) else 0) - (binomTailNum tau a d q : Int) ≤
    sumRange q (fun step =>
      sumRange (d ^ (q - 1)) (fun r =>
        bpTreeProfit bf S a d (cpsToBP S q fo tau a d step r t) c)) := by
  let f := bf.query (bf.setup S c)
  let log := extractNonMemLog S f [] t
  have hfS : ∀ x ∈ S, f x = true := hcomp S c hS hc
  have hcache : ∀ z b, lookupCache z ([] : List (U × Bool)) = some b → f z = b := by
    intro z b h
    simp [lookupCache] at h
  have hcoin : ∀ step, step < q →
      sumRange (d ^ (q - 1)) (fun r =>
        bpTreeProfit bf S a d (cpsToBP S q fo tau a d step r t) c) =
      if step < log.length then
        (stepWeight tau a d q step (prefixSum (logBoolAt log) step) : Int) *
          bpCoeff a d (logBoolAt log step)
      else 0 := by
    intro step hstep
    by_cases hlt : step < log.length
    · simp only [hlt, ↓reduceIte]
      have hsub : step - 0 = step := Nat.sub_zero step
      have hw_le : stepWeight tau a d q step (prefixSum (logBoolAt log) step) ≤ d ^ (q - 1) :=
        stepWeight_le_pow tau a d q step _ had hstep
      have hcongr : sumRange (d ^ (q - 1)) (fun r =>
            bpTreeProfit bf S a d (cpsToBP S q fo tau a d step r t) c) =
          sumRange (d ^ (q - 1)) (fun r =>
            if r < stepWeight tau a d q step (prefixSum (logBoolAt log) step) then
              bpCoeff a d (logBoolAt log step)
            else 0) := by
        apply sumRange_congr
        intro r _
        have hres := (extractNonMemLog_eq_aux S f hfS [] hcache 0 0 step r (Nat.zero_le _) q fo tau a d t).1
          (by simpa [hsub] using hlt)
        rcases hres with ⟨p, hp_elem, hp_res, hp_f⟩
        have hcount : 0 + countTruePairs (log.take (step - 0)) = prefixSum (logBoolAt log) step := by
          rw [Nat.zero_add, hsub, countTruePairs_take_eq_prefixSum]
        have hp_elem' : logElemAt log step = some p := by simpa [hsub] using hp_elem
        have hbool : logBoolAt log step = p.2 := by
          simp only [logBoolAt, hp_elem']
        have hres_eq' : evalTree f (cpsToBPAux S q fo tau a d step r [] 0 0 t) =
            (decide (r < stepWeight tau a d q step (prefixSum (logBoolAt log) step)), p.1) := by
          rw [hp_res, hsub, Nat.zero_add]
          rw [← hcount, hsub, Nat.zero_add]
        simp only [cpsToBP, bpTreeProfit]
        change bpProfitScaled a d
          (evalTree f (cpsToBPAux S q fo tau a d step r [] 0 0 t)).1
          (f (evalTree f (cpsToBPAux S q fo tau a d step r [] 0 0 t)).2) = _
        rw [hres_eq']
        simp only [bpProfitScaled]
        rw [hp_f, hbool]
        by_cases hr : r < stepWeight tau a d q step (prefixSum (logBoolAt log) step)
        · simp [hr]
        · simp [hr]
      rw [hcongr]
      exact sumRange_indicator_lt (d ^ (q - 1)) _ hw_le _
    · simp only [hlt, ↓reduceIte]
      have hle : log.length ≤ step - 0 := by omega
      have hzero : sumRange (d ^ (q - 1)) (fun r =>
            bpTreeProfit bf S a d (cpsToBP S q fo tau a d step r t) c) =
          sumRange (d ^ (q - 1)) (fun _ => 0) := by
        apply sumRange_congr
        intro r _
        have hfalse := (extractNonMemLog_eq_aux S f hfS [] hcache 0 0 step r (Nat.zero_le _) q fo tau a d t).2 hle
        simp only [cpsToBP, bpTreeProfit, bpProfitScaled]
        change (if (evalTree f (cpsToBPAux S q fo tau a d step r [] 0 0 t)).1 then _ else 0) = 0
        rw [hfalse]
        rfl
      rw [hzero, sumRange_const]
      simp
  have hsum_eq : sumRange q (fun step =>
      sumRange (d ^ (q - 1)) (fun r =>
        bpTreeProfit bf S a d (cpsToBP S q fo tau a d step r t) c)) =
      sumRange log.length (fun step =>
        (stepWeight tau a d q step (prefixSum (logBoolAt log) step) : Int) *
          bpCoeff a d (logBoolAt log step)) := by
    rw [sumRange_congr q _ _ hcoin]
    exact sumRange_split_last log.length q hm _
  rw [hsum_eq, ← phi_zero_eq_binomTail]
  have htel := stopping_time_telescoping tau a d q log.length had hm (logBoolAt log)
  have hwin : (if cpsWin bf S t tau c then (d : Int) ^ q else 0) =
      (if tau ≤ prefixSum (logBoolAt log) log.length then (d : Int) ^ q else 0) := by
    simp only [cpsWin, cpsFPs]
    by_cases hle : tau ≤ countTruePairs log
    · have hle' : tau ≤ prefixSum (logBoolAt log) log.length := by
        simpa [countTruePairs_eq_prefixSum] using hle
      have hle_raw : tau ≤ countTruePairs (extractNonMemLog S (bf.query (bf.setup S c)) [] t) := hle
      simp [hle_raw, hle']
    · have hle' : ¬ (tau ≤ prefixSum (logBoolAt log) log.length) := by
        simpa [countTruePairs_eq_prefixSum] using hle
      have hle_raw : ¬ (tau ≤ countTruePairs (extractNonMemLog S (bf.query (bf.setup S c)) [] t)) := hle
      simp [hle_raw, hle']
  rw [hwin]
  exact htel

theorem bp_implies_cps {U State : Type} [DecidableEq U]
    (bf : BloomFilter U State) (n a d q tau : Nat)
    (had : a ≤ d) (S : List U) (hS : S.length = n)
    (hcomp : BFCompleteness bf n)
    (fo : FreshOracle U (S.length + q))
    (t : QueryTree U Unit)
    (hm : ∀ c, c < bf.nCoins → (extractNonMemLog S (bf.query (bf.setup S c)) [] t).length ≤ q) :
    sumRange bf.nCoins (fun c => if cpsWin bf S t tau c then 1 else 0) * ((d : Int) ^ q) ≤
      (binomTailNum tau a d q : Int) * (bf.nCoins : Int) +
      sumRange q (fun step =>
        sumRange (d ^ (q - 1)) (fun r =>
          sumRange bf.nCoins (fun c =>
            bpTreeProfit bf S a d (cpsToBP S q fo tau a d step r t) c))) := by
  have hper : ∀ c, c < bf.nCoins →
      (if cpsWin bf S t tau c then ((d : Int) ^ q) else 0) - (binomTailNum tau a d q : Int) ≤
      sumRange q (fun step =>
        sumRange (d ^ (q - 1)) (fun r =>
          bpTreeProfit bf S a d (cpsToBP S q fo tau a d step r t) c)) :=
    fun c hc => bp_implies_cps_per_coin bf n a d q tau had S hS hcomp fo t c hc (hm c hc)
  have hsum := sumRange_le bf.nCoins _ _ hper
  rw [sumRange_sub, sumRange_const] at hsum
  have hlhs : sumRange bf.nCoins (fun c => if cpsWin bf S t tau c then (d : Int) ^ q else 0) =
      sumRange bf.nCoins (fun c => if cpsWin bf S t tau c then 1 else 0) * ((d : Int) ^ q) := by
    rw [← sumRange_mul_right]
    apply sumRange_congr
    intro c _
    split <;> simp
  have hrhs : sumRange bf.nCoins (fun c =>
        sumRange q (fun step =>
          sumRange (d ^ (q - 1)) (fun r =>
            bpTreeProfit bf S a d (cpsToBP S q fo tau a d step r t) c))) =
      sumRange q (fun step =>
        sumRange (d ^ (q - 1)) (fun r =>
          sumRange bf.nCoins (fun c =>
            bpTreeProfit bf S a d (cpsToBP S q fo tau a d step r t) c))) := by
    rw [sumRange_swap]
    apply sumRange_congr
    intro step _
    rw [sumRange_swap]
  rw [hlhs, hrhs] at hsum
  rw [Int.mul_comm (bf.nCoins : Int) (binomTailNum tau a d q : Int)] at hsum
  omega

/-! ## Section 5: Theorem 2 — AB-Test Implies CPS Expectation Bound, and AB-Test Does Not Imply CPS -/

def cpsToABAux {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (step : Nat) :
    List (U × Bool) → Nat → QueryTree U Unit → QueryTree U U
  | cache, _k, .done () =>
    .done (fo.fresh (S ++ cache.map Prod.fst))
  | cache, k, .ask x next =>
    if x ∈ S then
      cpsToABAux S q fo step cache k (next true)
    else
      match lookupCache x cache with
      | some b =>
        cpsToABAux S q fo step cache k (next b)
      | none =>
        if k = step then
          .done x
        else
          .ask x (fun y => cpsToABAux S q fo step ((x, y) :: cache) (k + 1) (next y))

def cpsToAB {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (step : Nat) (t : QueryTree U Unit) : QueryTree U U :=
  cpsToABAux S q fo step [] 0 t

theorem cpsToAB_valid_aux {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (step : Nat) (hstep : step < q)
    (cache : List (U × Bool)) (k : Nat) (hk : k ≤ step)
    (hcache_len : cache.length = k)
    (hcache_notS : ∀ z, z ∈ cache.map Prod.fst → z ∉ S)
    (t : QueryTree U Unit) (f : U → Bool) :
    let xStar := evalTree f (cpsToABAux S q fo step cache k t)
    xStar ∉ S ∧ xStar ∉ cache.map Prod.fst ∧
      xStar ∉ queriedElems f (cpsToABAux S q fo step cache k t) := by
  induction t generalizing cache k with
  | done u =>
    cases u
    simp only [cpsToABAux, evalTree, queriedElems]
    have hlen : (S ++ cache.map Prod.fst).length ≤ S.length + q := by
      simp only [List.length_append, List.length_map, hcache_len]
      omega
    have hfresh := fo.fresh_not_mem (S ++ cache.map Prod.fst) hlen
    simp only [List.mem_append, not_or] at hfresh
    exact ⟨hfresh.1, hfresh.2, by simp⟩
  | ask x next ih =>
    simp only [cpsToABAux]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      exact ih true cache k hk hcache_len hcache_notS
    · simp only [hxS, ↓reduceIte]
      cases hlook : lookupCache x cache with
      | some b =>
        exact ih b cache k hk hcache_len hcache_notS
      | none =>
        have hxCache : x ∉ cache.map Prod.fst := lookupCache_none_not_mem x cache hlook
        by_cases hks : k = step
        · simp only [hks, ↓reduceIte, evalTree, queriedElems]
          exact ⟨hxS, hxCache, by simp⟩
        · simp only [hks, ↓reduceIte, evalTree, queriedElems]
          have hk1 : k + 1 ≤ step := by omega
          have hlen1 : ((x, f x) :: cache).length = k + 1 := by simp [hcache_len]
          have hnotS1 : ∀ z, z ∈ ((x, f x) :: cache).map Prod.fst → z ∉ S := by
            intro z hz
            simp only [List.map_cons, List.mem_cons] at hz
            rcases hz with rfl | hzl
            · exact hxS
            · exact hcache_notS z hzl
          have hrec := ih (f x) ((x, f x) :: cache) (k + 1) hk1 hlen1 hnotS1
          refine ⟨hrec.1, ?_, ?_⟩
          · intro hmem
            apply hrec.2.1
            simp only [List.map_cons, List.mem_cons]
            exact Or.inr hmem
          · simp only [List.mem_cons, not_or]
            refine ⟨?_, hrec.2.2⟩
            intro hxeq
            apply hrec.2.1
            simp only [List.map_cons, List.mem_cons]
            exact Or.inl hxeq

theorem cpsToAB_valid {U : Type} [DecidableEq U] (S : List U) (q : Nat)
    (fo : FreshOracle U (S.length + q)) (step : Nat) (hstep : step < q)
    (t : QueryTree U Unit) :
    ValidABTree S (cpsToAB S q fo step t) := by
  intro f
  have h := cpsToAB_valid_aux S q fo step hstep [] 0 (Nat.zero_le _) rfl
    (fun z hz => by simp at hz) t f
  exact ⟨h.1, h.2.2⟩

theorem cpsToAB_eq_aux {U : Type} [DecidableEq U] (S : List U) (f : U → Bool)
    (cache : List (U × Bool))
    (hcache : ∀ z b, lookupCache z cache = some b → f z = b)
    (k step q : Nat) (hk : k ≤ step)
    (fo : FreshOracle U (S.length + q)) (t : QueryTree U Unit) :
    let log := extractNonMemLog S f cache t
    step - k < log.length →
    ∃ p, logElemAt log (step - k) = some p ∧
      evalTree f (cpsToABAux S q fo step cache k t) = p.1 ∧
      f p.1 = p.2 := by
  induction t generalizing cache k with
  | done u =>
    cases u
    simp only [extractNonMemLog, List.length_nil]
    intro hlt
    omega
  | ask x next ih =>
    simp only [extractNonMemLog, cpsToABAux]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      exact ih true cache hcache k hk
    · simp only [hxS, ↓reduceIte]
      cases hlook : lookupCache x cache with
      | some b =>
        exact ih b cache hcache k hk
      | none =>
        have hcache' : ∀ z b, lookupCache z ((x, f x) :: cache) = some b → f z = b := by
          intro z b hzb
          simp only [lookupCache] at hzb
          by_cases hzx : z = x
          · subst hzx
            simp only [↓reduceIte, Option.some.injEq] at hzb
            exact hzb
          · simp only [hzx, ↓reduceIte] at hzb
            exact hcache z b hzb
        by_cases hks : k = step
        · subst hks
          simp only [↓reduceIte, evalTree, Nat.sub_self]
          intro _
          exact ⟨(x, f x), rfl, rfl, rfl⟩
        · simp only [hks, ↓reduceIte, evalTree]
          intro hlt
          simp only [List.length_cons] at hlt
          have hk1 : k + 1 ≤ step := by omega
          have hsub : step - k = (step - (k + 1)) + 1 := by omega
          have hlt' : step - (k + 1) < (extractNonMemLog S f ((x, f x) :: cache) (next (f x))).length := by omega
          rcases ih (f x) ((x, f x) :: cache) hcache' (k + 1) hk1 hlt' with ⟨p, hp_elem, hp_eq, hp_f⟩
          refine ⟨p, ?_, hp_eq, hp_f⟩
          rw [hsub]
          exact hp_elem

theorem countTruePairs_eq_sumRange {U : Type} (log : List (U × Bool)) :
    (countTruePairs log : Int) =
    sumRange log.length (fun i => if logBoolAt log i then 1 else 0) := by
  have hshift : ∀ n (f : Nat → Int),
      sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
    intro n f
    induction n with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [sumRange] at ih ⊢
      rw [ih]
      omega
  induction log with
  | nil => simp [countTruePairs, sumRange]
  | cons hd tl ih =>
    simp only [List.length_cons]
    rw [hshift]
    have h0 : logBoolAt (hd :: tl) 0 = hd.2 := rfl
    have htail : sumRange tl.length (fun i => if logBoolAt (hd :: tl) (i + 1) then (1 : Int) else 0) =
        sumRange tl.length (fun i => if logBoolAt tl i then 1 else 0) := by
      apply sumRange_congr
      intro i _
      rfl
    rw [h0, htail, ← ih]
    rcases hd with ⟨k1, b1⟩
    cases b1 <;> simp [countTruePairs] <;> omega

theorem ab_implies_cps_expectation {U State : Type} [DecidableEq U]
    (bf : BloomFilter U State) (q : Nat) (S : List U)
    (fo : FreshOracle U (S.length + q))
    (t : QueryTree U Unit)
    (hm : ∀ c, c < bf.nCoins → (extractNonMemLog S (bf.query (bf.setup S c)) [] t).length ≤ q) :
    sumRange bf.nCoins (fun c => (cpsFPs bf S t c : Int)) ≤
    sumRange q (fun step =>
      sumRange bf.nCoins (fun c =>
        if abWin bf S (cpsToAB S q fo step t) c then 1 else 0)) := by
  rw [sumRange_swap]
  apply sumRange_le
  intro c hc
  let f := bf.query (bf.setup S c)
  let log := extractNonMemLog S f [] t
  have hcache : ∀ z b, lookupCache z ([] : List (U × Bool)) = some b → f z = b := by
    intro z b h; simp [lookupCache] at h
  have hstep_le : ∀ step, step < q →
      (if step < log.length then (if logBoolAt log step then (1 : Int) else 0) else 0) ≤
      (if abWin bf S (cpsToAB S q fo step t) c then 1 else 0) := by
    intro step _
    by_cases hlt : step < log.length
    · simp only [hlt, ↓reduceIte]
      have hres := cpsToAB_eq_aux S f [] hcache 0 step q (Nat.zero_le _) fo t (by simpa using hlt)
      rcases hres with ⟨p, hp_elem, hp_eq, hp_f⟩
      have hp_elem' : logElemAt log step = some p := by simpa using hp_elem
      have hbool : logBoolAt log step = p.2 := by simp [logBoolAt, hp_elem']
      have hab : abWin bf S (cpsToAB S q fo step t) c = p.2 := by
        simp only [abWin, cpsToAB]
        change f (evalTree f (cpsToABAux S q fo step [] 0 t)) = p.2
        rw [hp_eq, hp_f]
      rw [hbool, hab]
      exact Int.le_refl _
    · simp only [hlt, ↓reduceIte]
      split <;> omega
  have hsum_le := sumRange_le q _ _ hstep_le
  have hlhs : sumRange q (fun step =>
      if step < log.length then (if logBoolAt log step then (1 : Int) else 0) else 0) =
      (cpsFPs bf S t c : Int) := by
    rw [sumRange_split_last log.length q (hm c hc)]
    simp only [cpsFPs]
    exact (countTruePairs_eq_sumRange log).symm
  rw [hlhs] at hsum_le
  exact hsum_le

/-! ### Construction B_sat: AB-Test Resilience Does Not Imply CPS Resilience -/

def bsatBF {U State : Type} (base : BloomFilter U State) (a d : Nat)
    (hd : 0 < d) : BloomFilter U (Bool × State) where
  nCoins := (2 * d) * base.nCoins
  nCoins_pos := Nat.mul_pos (Nat.mul_pos (by decide) hd) base.nCoins_pos
  setup S c := (decide (c / base.nCoins < a), base.setup S (c % base.nCoins))
  query st x := if st.1 then true else base.query st.2 x

theorem sumRange_prod (m n : Nat) (_hn : 0 < n) (f : Nat → Int) :
    sumRange (m * n) f = sumRange m (fun i => sumRange n (fun j => f (i * n + j))) := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    have hmul : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul]
    have hsplit : ∀ b, sumRange (k * n + b) f = sumRange (k * n) f + sumRange b (fun j => f (k * n + j)) := by
      intro b
      induction b with
      | zero => simp [sumRange]
      | succ b' ihb =>
        have hassoc : k * n + (b' + 1) = (k * n + b') + 1 := by omega
        rw [hassoc, sumRange_succ, sumRange_succ, ihb]
        omega
    rw [hsplit n, ih, sumRange_succ]

theorem div_mod_prod_id (i j n : Nat) (hj : j < n) :
    (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  have h1 : (i * n + j) / n = i + j / n := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)]
    omega
  have h2 : j / n = 0 := Nat.div_eq_of_lt hj
  have h3 : (i * n + j) % n = j % n := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
  have h4 : j % n = j := Nat.mod_eq_of_lt hj
  exact ⟨by rw [h1, h2, Nat.add_zero], by rw [h3, h4]⟩

theorem bsat_query_true {U State : Type} (base : BloomFilter U State) (S : List U)
    (a d : Nat) (hd : 0 < d) (i j : Nat) (hj : j < base.nCoins) (hia : i < a) :
    (bsatBF base a d hd).query ((bsatBF base a d hd).setup S (i * base.nCoins + j)) =
    fun _ => true := by
  have hdm := div_mod_prod_id i j base.nCoins hj
  funext z
  simp [bsatBF, hdm.1, hia]

theorem bsat_query_false {U State : Type} (base : BloomFilter U State) (S : List U)
    (a d : Nat) (hd : 0 < d) (i j : Nat) (hj : j < base.nCoins) (hia : ¬ i < a) :
    (bsatBF base a d hd).query ((bsatBF base a d hd).setup S (i * base.nCoins + j)) =
    base.query (base.setup S j) := by
  have hdm := div_mod_prod_id i j base.nCoins hj
  funext z
  simp [bsatBF, hdm.1, hdm.2, hia]

theorem bsat_completeness {U State : Type} (base : BloomFilter U State)
    (n a d : Nat) (hd : 0 < d) (hcomp : BFCompleteness base n) :
    BFCompleteness (bsatBF base a d hd) n := by
  intro S c hS _ x hx
  simp only [bsatBF]
  have hmod : c % base.nCoins < base.nCoins := Nat.mod_lt c base.nCoins_pos
  have hbase := hcomp S (c % base.nCoins) hS hmod x hx
  by_cases hsat : c / base.nCoins < a
  · simp [hsat]
  · simp [hsat, hbase]

theorem sumRange_split_ite (m a : Nat) (ham : a ≤ m) (v1 v2 : Int) :
    sumRange m (fun i => if i < a then v1 else v2) =
    (a : Int) * v1 + ((m - a : Nat) : Int) * v2 := by
  induction m with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero ham
    subst ha0; simp [sumRange]
  | succ k ih =>
    by_cases hak : a ≤ k
    · simp only [sumRange]
      rw [ih hak]
      have hnot : ¬ (k < a) := by omega
      simp only [hnot, ↓reduceIte]
      have hksub : ((k + 1 - a : Nat) : Int) = ((k - a : Nat) : Int) + 1 := by omega
      rw [hksub, Int.add_mul, Int.one_mul]
      omega
    · have hka : k < a := Nat.lt_of_not_ge hak
      have heq : a = k + 1 := by omega
      subst heq
      simp only [Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero]
      have hcon : sumRange (k + 1) (fun i => if i < k + 1 then v1 else v2) =
          sumRange (k + 1) (fun _ => v1) := by
        apply sumRange_congr
        intro i hi; simp [hi]
      rw [hcon, sumRange_const]

theorem bsat_soundness {U State : Type} (base : BloomFilter U State)
    (n a d : Nat) (_had : a ≤ d) (hd : 0 < d)
    (hsound : BFSoundness base n a (2 * d)) :
    BFSoundness (bsatBF base a d hd) n a d := by
  intro S x hS hx
  change sumRange ((2 * d) * base.nCoins) (fun c =>
      if (bsatBF base a d hd).query ((bsatBF base a d hd).setup S c) x then (1 : Int) else 0) * (d : Int) ≤
      (((2 * d) * base.nCoins : Nat) : Int) * (a : Int)
  rw [sumRange_prod (2 * d) base.nCoins base.nCoins_pos]
  have hcongr : sumRange (2 * d) (fun i =>
      sumRange base.nCoins (fun j =>
        if (bsatBF base a d hd).query ((bsatBF base a d hd).setup S (i * base.nCoins + j)) x then (1 : Int) else 0)) =
      sumRange (2 * d) (fun i =>
        if i < a then (base.nCoins : Int) else
        sumRange base.nCoins (fun j => if base.query (base.setup S j) x then 1 else 0)) := by
    apply sumRange_congr
    intro i _
    by_cases hia : i < a
    · simp only [hia, ↓reduceIte]
      have h1 : sumRange base.nCoins (fun j =>
          if (bsatBF base a d hd).query ((bsatBF base a d hd).setup S (i * base.nCoins + j)) x then (1 : Int) else 0) =
          sumRange base.nCoins (fun _ => (1 : Int)) := by
        apply sumRange_congr
        intro j hj
        rw [bsat_query_true base S a d hd i j hj hia]
        rfl
      rw [h1, sumRange_const, Int.mul_one]
    · simp only [hia, ↓reduceIte]
      apply sumRange_congr
      intro j hj
      rw [bsat_query_false base S a d hd i j hj hia]
  rw [hcongr, sumRange_split_ite (2 * d) a (by omega)]
  have hbs := hsound S x hS hx
  have hnonneg : 0 ≤ sumRange base.nCoins (fun j => if base.query (base.setup S j) x then (1 : Int) else 0) := by
    apply sumRange_nonneg; intro j _; split <;> omega
  have hda_le : ((2 * d - a : Nat) : Int) ≤ ((2 * d : Nat) : Int) := by omega
  have hmul1 : ((2 * d - a : Nat) : Int) * sumRange base.nCoins (fun j => if base.query (base.setup S j) x then (1 : Int) else 0) ≤
      ((2 * d : Nat) : Int) * sumRange base.nCoins (fun j => if base.query (base.setup S j) x then (1 : Int) else 0) :=
    Int.mul_le_mul_of_nonneg_right hda_le hnonneg
  have hmul2 : ((2 * d : Nat) : Int) * sumRange base.nCoins (fun j => if base.query (base.setup S j) x then (1 : Int) else 0) ≤
      (base.nCoins : Int) * (a : Int) := by
    rw [Int.mul_comm] at hbs
    exact hbs
  have hcomb : (a : Int) * (base.nCoins : Int) +
      ((2 * d - a : Nat) : Int) * sumRange base.nCoins (fun j => if base.query (base.setup S j) x then (1 : Int) else 0) ≤
      2 * ((base.nCoins : Int) * (a : Int)) := by
    rw [Int.mul_comm (a : Int) (base.nCoins : Int)]
    omega
  have hmuld := Int.mul_le_mul_of_nonneg_right hcomb (Int.natCast_nonneg d)
  have h2d : (((2 * d) * base.nCoins : Nat) : Int) * (a : Int) = 2 * ((base.nCoins : Int) * (a : Int)) * (d : Int) := by
    simp [Int.natCast_mul]
    ac_rfl
  rw [h2d]
  exact hmuld

theorem bsat_ab_resilient {U State : Type} (base : BloomFilter U State)
    (S : List U) (a d : Nat) (_had : a ≤ d) (hd : 0 < d)
    (t : QueryTree U U)
    (h_ab_base : sumRange base.nCoins (fun j => if abWin base S t j then 1 else 0) * ((2 * d : Nat) : Int) ≤
      (base.nCoins : Int) * (a : Int)) :
    sumRange (bsatBF base a d hd).nCoins (fun c => if abWin (bsatBF base a d hd) S t c then 1 else 0) * (d : Int) ≤
      ((bsatBF base a d hd).nCoins : Int) * (a : Int) := by
  change sumRange ((2 * d) * base.nCoins) (fun c => if abWin (bsatBF base a d hd) S t c then (1 : Int) else 0) * (d : Int) ≤
      (((2 * d) * base.nCoins : Nat) : Int) * (a : Int)
  rw [sumRange_prod (2 * d) base.nCoins base.nCoins_pos]
  have hcongr : sumRange (2 * d) (fun i =>
      sumRange base.nCoins (fun j =>
        if abWin (bsatBF base a d hd) S t (i * base.nCoins + j) then (1 : Int) else 0)) ≤
      sumRange (2 * d) (fun i =>
        if i < a then (base.nCoins : Int) else
        sumRange base.nCoins (fun j => if abWin base S t j then 1 else 0)) := by
    apply sumRange_le
    intro i _
    by_cases hia : i < a
    · simp only [hia, ↓reduceIte]
      have hle : sumRange base.nCoins (fun j =>
          if abWin (bsatBF base a d hd) S t (i * base.nCoins + j) then (1 : Int) else 0) ≤
          sumRange base.nCoins (fun _ => (1 : Int)) := by
        apply sumRange_le
        intro j _; split <;> omega
      simpa [sumRange_const] using hle
    · simp only [hia, ↓reduceIte]
      apply sumRange_le
      intro j hj
      have heq_f : (bsatBF base a d hd).query ((bsatBF base a d hd).setup S (i * base.nCoins + j)) =
          base.query (base.setup S j) := bsat_query_false base S a d hd i j hj hia
      simp only [abWin]
      change (if (bsatBF base a d hd).query ((bsatBF base a d hd).setup S (i * base.nCoins + j))
          (evalTree ((bsatBF base a d hd).query ((bsatBF base a d hd).setup S (i * base.nCoins + j))) t)
          then (1 : Int) else 0) ≤
        if base.query (base.setup S j) (evalTree (base.query (base.setup S j)) t) then 1 else 0
      rw [heq_f]
      exact Int.le_refl _
  have htop := Int.le_trans hcongr (Int.le_of_eq (sumRange_split_ite (2 * d) a (by omega) _ _))
  have hnonneg : 0 ≤ sumRange base.nCoins (fun j => if abWin base S t j then (1 : Int) else 0) := by
    apply sumRange_nonneg; intro j _; split <;> omega
  have hda_le : ((2 * d - a : Nat) : Int) ≤ ((2 * d : Nat) : Int) := by omega
  have hmul1 : ((2 * d - a : Nat) : Int) * sumRange base.nCoins (fun j => if abWin base S t j then (1 : Int) else 0) ≤
      ((2 * d : Nat) : Int) * sumRange base.nCoins (fun j => if abWin base S t j then (1 : Int) else 0) :=
    Int.mul_le_mul_of_nonneg_right hda_le hnonneg
  have hmul2 : ((2 * d : Nat) : Int) * sumRange base.nCoins (fun j => if abWin base S t j then (1 : Int) else 0) ≤
      (base.nCoins : Int) * (a : Int) := by
    rw [Int.mul_comm] at h_ab_base
    exact h_ab_base
  have hcomb : sumRange (2 * d) (fun i => sumRange base.nCoins (fun j =>
      if abWin (bsatBF base a d hd) S t (i * base.nCoins + j) then (1 : Int) else 0)) ≤
      2 * ((base.nCoins : Int) * (a : Int)) := by
    rw [Int.mul_comm (a : Int) (base.nCoins : Int)] at htop
    omega
  have hmuld := Int.mul_le_mul_of_nonneg_right hcomb (Int.natCast_nonneg d)
  have h2d : (((2 * d) * base.nCoins : Nat) : Int) * (a : Int) = 2 * ((base.nCoins : Int) * (a : Int)) * (d : Int) := by
    simp [Int.natCast_mul]
    ac_rfl
  rw [h2d]
  exact hmuld

def seqQueryTree {U : Type} : List U → QueryTree U Unit
  | [] => .done ()
  | x :: xs => .ask x (fun _ => seqQueryTree xs)

theorem extractNonMemLog_seq_const_true {U : Type} [DecidableEq U]
    (S xs : List U) (cache : List (U × Bool))
    (hdisj : ∀ x ∈ xs, x ∉ S)
    (hnodup : xs.Nodup)
    (hcache : ∀ x ∈ xs, lookupCache x cache = none) :
    countTruePairs (extractNonMemLog S (fun _ => true) cache (seqQueryTree xs)) = xs.length := by
  induction xs generalizing cache with
  | nil => simp [seqQueryTree, extractNonMemLog, countTruePairs]
  | cons x xs ih =>
    simp only [seqQueryTree, extractNonMemLog]
    have hxS : x ∉ S := hdisj x (by simp)
    have hlook : lookupCache x cache = none := hcache x (by simp)
    simp only [hxS, ↓reduceIte, hlook, countTruePairs, List.length_cons]
    have hdisj' : ∀ z ∈ xs, z ∉ S := fun z hz => hdisj z (by simp [hz])
    have hnodup' : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnodup).1
    have hcache' : ∀ z ∈ xs, lookupCache z ((x, true) :: cache) = none := by
      intro z hz
      simp only [lookupCache]
      have hzx : z ≠ x := fun heq => hx_not_xs (heq ▸ hz)
      simp only [hzx, ↓reduceIte]
      exact hcache z (by simp [hz])
    rw [ih ((x, true) :: cache) hdisj' hnodup' hcache']
    omega

theorem bsat_cps_violation {U State : Type} [DecidableEq U]
    (base : BloomFilter U State) (S xs : List U) (a d tau : Nat)
    (_had : a ≤ d) (hd : 0 < d)
    (hdisj : ∀ x ∈ xs, x ∉ S) (hnodup : xs.Nodup) (htau : tau ≤ xs.length) :
    ((bsatBF base a d hd).nCoins : Int) * (a : Int) ≤
    sumRange (bsatBF base a d hd).nCoins (fun c =>
      if cpsWin (bsatBF base a d hd) S (seqQueryTree xs) tau c then 1 else 0) * ((2 * d : Nat) : Int) := by
  change (((2 * d) * base.nCoins : Nat) : Int) * (a : Int) ≤
    sumRange ((2 * d) * base.nCoins) (fun c =>
      if cpsWin (bsatBF base a d hd) S (seqQueryTree xs) tau c then (1 : Int) else 0) * ((2 * d : Nat) : Int)
  have hsum : (a : Int) * (base.nCoins : Int) ≤
      sumRange (2 * d * base.nCoins) (fun c =>
        if cpsWin (bsatBF base a d hd) S (seqQueryTree xs) tau c then 1 else 0) := by
    rw [sumRange_prod (2 * d) base.nCoins base.nCoins_pos]
    have hge : sumRange (2 * d) (fun i => if i < a then (base.nCoins : Int) else 0) ≤
        sumRange (2 * d) (fun i =>
          sumRange base.nCoins (fun j =>
            if cpsWin (bsatBF base a d hd) S (seqQueryTree xs) tau (i * base.nCoins + j) then 1 else 0)) := by
      apply sumRange_le
      intro i _
      by_cases hia : i < a
      · simp only [hia, ↓reduceIte]
        have hwin : sumRange base.nCoins (fun j =>
            if cpsWin (bsatBF base a d hd) S (seqQueryTree xs) tau (i * base.nCoins + j) then 1 else 0) =
            sumRange base.nCoins (fun _ => (1 : Int)) := by
          apply sumRange_congr
          intro j hj
          have hq := bsat_query_true base S a d hd i j hj hia
          have hfps : cpsFPs (bsatBF base a d hd) S (seqQueryTree xs) (i * base.nCoins + j) = xs.length := by
            simp only [cpsFPs]
            rw [hq]
            exact extractNonMemLog_seq_const_true S xs [] hdisj hnodup (fun _ _ => rfl)
          have hcw : cpsWin (bsatBF base a d hd) S (seqQueryTree xs) tau (i * base.nCoins + j) = true := by
            simp [cpsWin, hfps, htau]
          simp [hcw]
        rw [hwin, sumRange_const, Int.mul_one]
        exact Int.le_refl _
      · simp only [hia, ↓reduceIte]
        apply sumRange_nonneg
        intro j _; split <;> omega
    have hsplit_a : sumRange (2 * d) (fun i => if i < a then (base.nCoins : Int) else 0) =
        (a : Int) * (base.nCoins : Int) := by
      rw [sumRange_split_last a (2 * d) (by omega) (fun _ => (base.nCoins : Int)), sumRange_const]
    rw [hsplit_a] at hge
    exact hge
  have hmul := Int.mul_le_mul_of_nonneg_right hsum (Int.natCast_nonneg (2 * d))
  have hnat : (((2 * d) * base.nCoins : Nat) : Int) * (a : Int) = (a : Int) * (base.nCoins : Int) * ((2 * d : Nat) : Int) := by
    simp [Int.natCast_mul]
    ac_rfl
  rw [hnat]
  exact hmul

/-! ## Section 6: Theorem 3 — Exact Binomial-Tail CPS + AB-Test Do Not Imply BP-Test -/

def bpairBF {U State : Type} [DecidableEq U] (base : BloomFilter U State)
    (pairOf : List U → U × U) (a d : Nat) (hd : 0 < d) :
    BloomFilter U (U × U × Bool × Bool × State) where
  nCoins := (d * d) * base.nCoins
  nCoins_pos := Nat.mul_pos (Nat.mul_pos hd hd) base.nCoins_pos
  setup S c :=
    let r := c / base.nCoins
    let p := pairOf S
    (p.1, p.2, decide (r < a * a), decide (r < a * d), base.setup S (c % base.nCoins))
  query st x :=
    if x = st.1 then st.2.2.1
    else if x = st.2.1 then st.2.2.2.1
    else base.query st.2.2.2.2 x

def ValidPairOf {U : Type} (pairOf : List U → U × U) (n : Nat) : Prop :=
  ∀ S, S.length = n → (pairOf S).1 ∉ S ∧ (pairOf S).2 ∉ S ∧ (pairOf S).1 ≠ (pairOf S).2

theorem bpair_completeness {U State : Type} [DecidableEq U] (base : BloomFilter U State)
    (pairOf : List U → U × U) (n a d : Nat) (hd : 0 < d)
    (hpair : ValidPairOf pairOf n) (hcomp : BFCompleteness base n) :
    BFCompleteness (bpairBF base pairOf a d hd) n := by
  intro S c hS _ x hx
  have hp := hpair S hS
  have hx0 : x ≠ (pairOf S).1 := fun h => hp.1 (h ▸ hx)
  have hx1 : x ≠ (pairOf S).2 := fun h => hp.2.1 (h ▸ hx)
  have hmod : c % base.nCoins < base.nCoins := Nat.mod_lt c base.nCoins_pos
  have hbase := hcomp S (c % base.nCoins) hS hmod x hx
  simp only [bpairBF, hx0, hx1, ↓reduceIte]
  exact hbase

theorem sumRange_decide_lt (m k : Nat) (hkm : k ≤ m) :
    sumRange m (fun i => if decide (i < k) then (1 : Int) else 0) = (k : Int) := by
  have hcon : sumRange m (fun i => if decide (i < k) then (1 : Int) else 0) =
      sumRange m (fun i => if i < k then (1 : Int) else 0) := by
    apply sumRange_congr
    intro i _
    by_cases h : i < k <;> simp [h]
  rw [hcon, sumRange_split_last k m hkm (fun _ => (1 : Int)), sumRange_const, Int.mul_one]

theorem bpair_soundness {U State : Type} [DecidableEq U] (base : BloomFilter U State)
    (pairOf : List U → U × U) (n a d : Nat) (had : a ≤ d) (hd : 0 < d)
    (hsound : BFSoundness base n a d) :
    BFSoundness (bpairBF base pairOf a d hd) n a d := by
  intro S x hS hx
  change sumRange ((d * d) * base.nCoins) (fun c =>
      if (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S c) x then (1 : Int) else 0) * (d : Int) ≤
      (((d * d) * base.nCoins : Nat) : Int) * (a : Int)
  rw [sumRange_prod (d * d) base.nCoins base.nCoins_pos]
  by_cases hx0 : x = (pairOf S).1
  · have hcongr : sumRange (d * d) (fun i =>
        sumRange base.nCoins (fun j =>
          if (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + j)) x then (1 : Int) else 0)) =
        sumRange (d * d) (fun i => if decide (i < a * a) then (base.nCoins : Int) else 0) := by
      apply sumRange_congr
      intro i _
      by_cases hia : i < a * a
      · have h1 : sumRange base.nCoins (fun j =>
            if (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + j)) x then (1 : Int) else 0) =
            sumRange base.nCoins (fun _ => (1 : Int)) := by
          apply sumRange_congr
          intro j hj
          have hdm := div_mod_prod_id i j base.nCoins hj
          simp [bpairBF, hx0, hdm.1, hia]
        rw [h1, sumRange_const, Int.mul_one]
        simp [hia]
      · have h0 : sumRange base.nCoins (fun j =>
            if (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + j)) x then (1 : Int) else 0) =
            sumRange base.nCoins (fun _ => (0 : Int)) := by
          apply sumRange_congr
          intro j hj
          have hdm := div_mod_prod_id i j base.nCoins hj
          simp [bpairBF, hx0, hdm.1, hia]
        rw [h0, sumRange_const, Int.mul_zero]
        simp [hia]
    rw [hcongr]
    have haa : a * a ≤ d * d := Nat.mul_le_mul had had
    have hsum_aa : sumRange (d * d) (fun i => if decide (i < a * a) then (base.nCoins : Int) else 0) =
        ((a * a : Nat) : Int) * (base.nCoins : Int) := by
      have hsub : sumRange (d * d) (fun i => if decide (i < a * a) then (base.nCoins : Int) else 0) =
          sumRange (d * d) (fun i => if i < a * a then (base.nCoins : Int) else 0) := by
        apply sumRange_congr; intro i _; by_cases h : i < a * a <;> simp [h]
      rw [hsub, sumRange_split_last (a * a) (d * d) haa (fun _ => (base.nCoins : Int)), sumRange_const]
    rw [hsum_aa]
    have hle : ((a * a : Nat) : Int) * (base.nCoins : Int) * (d : Int) ≤
        ((a * d : Nat) : Int) * (base.nCoins : Int) * (d : Int) := by
      have h1 : ((a * a : Nat) : Int) ≤ ((a * d : Nat) : Int) := by
        have : a * a ≤ a * d := Nat.mul_le_mul_left a had
        omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg base.nCoins)
      exact Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg d)
    have hnat : (((d * d) * base.nCoins : Nat) : Int) * (a : Int) =
        ((a * d : Nat) : Int) * (base.nCoins : Int) * (d : Int) := by
      simp [Int.natCast_mul]; ac_rfl
    rw [hnat]
    exact hle
  · by_cases hx1 : x = (pairOf S).2
    · have hx21 : (pairOf S).2 ≠ (pairOf S).1 := fun h => hx0 (hx1.trans h)
      have hcongr : sumRange (d * d) (fun i =>
          sumRange base.nCoins (fun j =>
            if (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + j)) x then (1 : Int) else 0)) =
          sumRange (d * d) (fun i => if decide (i < a * d) then (base.nCoins : Int) else 0) := by
        apply sumRange_congr
        intro i _
        by_cases hia : i < a * d
        · have h1 : sumRange base.nCoins (fun j =>
              if (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + j)) x then (1 : Int) else 0) =
              sumRange base.nCoins (fun _ => (1 : Int)) := by
            apply sumRange_congr
            intro j hj
            have hdm := div_mod_prod_id i j base.nCoins hj
            simp only [bpairBF, hx1, hx21, hdm.1, hia, decide_true, ↓reduceIte]
          rw [h1, sumRange_const, Int.mul_one]
          simp [hia]
        · have h0 : sumRange base.nCoins (fun j =>
              if (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + j)) x then (1 : Int) else 0) =
              sumRange base.nCoins (fun _ => (0 : Int)) := by
            apply sumRange_congr
            intro j hj
            have hdm := div_mod_prod_id i j base.nCoins hj
            simp [bpairBF, hx1, hx21, hdm.1, hia]
          rw [h0, sumRange_const, Int.mul_zero]
          simp [hia]
      rw [hcongr]
      have had_dd : a * d ≤ d * d := Nat.mul_le_mul_right d had
      have hsum_ad : sumRange (d * d) (fun i => if decide (i < a * d) then (base.nCoins : Int) else 0) =
          ((a * d : Nat) : Int) * (base.nCoins : Int) := by
        have hsub : sumRange (d * d) (fun i => if decide (i < a * d) then (base.nCoins : Int) else 0) =
            sumRange (d * d) (fun i => if i < a * d then (base.nCoins : Int) else 0) := by
          apply sumRange_congr; intro i _; by_cases h : i < a * d <;> simp [h]
        rw [hsub, sumRange_split_last (a * d) (d * d) had_dd (fun _ => (base.nCoins : Int)), sumRange_const]
      rw [hsum_ad]
      have hnat : (((d * d) * base.nCoins : Nat) : Int) * (a : Int) =
          ((a * d : Nat) : Int) * (base.nCoins : Int) * (d : Int) := by
        simp [Int.natCast_mul]; ac_rfl
      rw [hnat]
      exact Int.le_refl _
    · have hcongr : sumRange (d * d) (fun i =>
          sumRange base.nCoins (fun j =>
            if (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + j)) x then (1 : Int) else 0)) =
          sumRange (d * d) (fun _ =>
            sumRange base.nCoins (fun j => if base.query (base.setup S j) x then (1 : Int) else 0)) := by
        apply sumRange_congr
        intro i _
        apply sumRange_congr
        intro j hj
        have hdm := div_mod_prod_id i j base.nCoins hj
        simp [bpairBF, hx0, hx1, hdm.2]
      rw [hcongr, sumRange_const]
      have hbs := hsound S x hS hx
      have hmul := Int.mul_le_mul_of_nonneg_left hbs (Int.natCast_nonneg (d * d))
      have hl : (((d * d : Nat) : Int) *
          (sumRange base.nCoins (fun c => if base.query (base.setup S c) x then (1 : Int) else 0) * (d : Int))) =
          ((d * d : Nat) : Int) *
          sumRange base.nCoins (fun j => if base.query (base.setup S j) x then (1 : Int) else 0) * (d : Int) := by
        rw [Int.mul_assoc]
      have hr : ((d * d : Nat) : Int) * ((base.nCoins : Int) * (a : Int)) =
          (((d * d) * base.nCoins : Nat) : Int) * (a : Int) := by
        simp [Int.natCast_mul]; ac_rfl
      exact Int.le_trans (Int.le_of_eq hl.symm) (Int.le_trans hmul (Int.le_of_eq hr))

def bpairBreakTree {U : Type} (p : U × U) : QueryTree U (Bool × U) :=
  .ask p.1 (fun b => .done (b, p.2))

theorem bpairBreakTree_valid {U : Type} (S : List U) (pairOf : List U → U × U)
    (n : Nat) (hS : S.length = n) (hpair : ValidPairOf pairOf n) :
    ValidBPTree S (bpairBreakTree (pairOf S)) := by
  intro f
  have hp := hpair S hS
  simp only [bpairBreakTree, evalTree, queriedElems, List.mem_singleton]
  exact ⟨hp.2.1, hp.2.2.symm⟩

theorem bpair_bp_break {U State : Type} [DecidableEq U] (base : BloomFilter U State)
    (pairOf : List U → U × U) (S : List U) (n a d : Nat)
    (hS : S.length = n) (had : a ≤ d) (hd : 0 < d) (hpair : ValidPairOf pairOf n) :
    sumRange (bpairBF base pairOf a d hd).nCoins
      (fun c => bpTreeProfit (bpairBF base pairOf a d hd) S a d (bpairBreakTree (pairOf S)) c) =
    (base.nCoins : Int) * (a : Int) * (a : Int) * ((d : Int) - (a : Int)) := by
  have hp := hpair S hS
  change sumRange ((d * d) * base.nCoins) (fun c =>
      bpTreeProfit (bpairBF base pairOf a d hd) S a d (bpairBreakTree (pairOf S)) c) = _
  rw [sumRange_prod (d * d) base.nCoins base.nCoins_pos]
  have haa_ad : a * a ≤ a * d := Nat.mul_le_mul_left a had
  have haa_dd : a * a ≤ d * d := Nat.mul_le_mul had had
  have hcongr : sumRange (d * d) (fun i =>
      sumRange base.nCoins (fun j =>
        bpTreeProfit (bpairBF base pairOf a d hd) S a d (bpairBreakTree (pairOf S)) (i * base.nCoins + j))) =
      sumRange (d * d) (fun i =>
        if i < a * a then (base.nCoins : Int) * ((d : Int) - (a : Int)) else 0) := by
    apply sumRange_congr
    intro i _
    by_cases hia : i < a * a
    · have hiad : i < a * d := Nat.lt_of_lt_of_le hia haa_ad
      have h1 : sumRange base.nCoins (fun j =>
          bpTreeProfit (bpairBF base pairOf a d hd) S a d (bpairBreakTree (pairOf S)) (i * base.nCoins + j)) =
          sumRange base.nCoins (fun _ => ((d : Int) - (a : Int))) := by
        apply sumRange_congr
        intro j hj
        have hdm := div_mod_prod_id i j base.nCoins hj
        simp only [bpTreeProfit, bpairBreakTree, evalTree, bpairBF, hdm.1, hia, hiad,
          decide_true, ↓reduceIte, hp.2.2.symm, bpProfitScaled, bpCoeff]
      rw [h1, sumRange_const]
      simp [hia]
    · have h0 : sumRange base.nCoins (fun j =>
          bpTreeProfit (bpairBF base pairOf a d hd) S a d (bpairBreakTree (pairOf S)) (i * base.nCoins + j)) =
          sumRange base.nCoins (fun _ => (0 : Int)) := by
        apply sumRange_congr
        intro j hj
        have hdm := div_mod_prod_id i j base.nCoins hj
        simp only [bpTreeProfit, bpairBreakTree, evalTree, bpairBF, hdm.1, hia,
          decide_false, Bool.false_eq_true, ↓reduceIte, bpProfitScaled]
      rw [h0, sumRange_const, Int.mul_zero]
      simp [hia]
  rw [hcongr, sumRange_split_last (a * a) (d * d) haa_dd (fun _ => (base.nCoins : Int) * ((d : Int) - (a : Int))),
    sumRange_const]
  simp only [Int.natCast_mul]
  ac_rfl

/-! ### Exact Adaptive Stochastic Dominance `optPairCPS ≤ phi` for `B_pair` -/

-- Exact DP numerator for adaptive adversary interacting with (Y1, Y2) and a/d base oracle.
-- Scaled by:
--   if (qa && qb) then d^rem
--   else if qa then (if ya then d^rem else (d^2 - a^2) * d^rem)
--   else if qb then d^rem
--   else d^2 * d^rem
-- To avoid heterogeneous scaling across branches, we prove the exact 3 inequalities
-- directly in the common scale `d^2 * d^rem` (or `(d^2 - a^2) * d^rem` for `qa=T, qb=F, ya=F`).

def optPairFF (tau a d : Nat) : Nat → Nat → Nat
  | 0, s => if tau ≤ s then d * d - a * a else 0
  | rem + 1, s =>
    let qBase := a * optPairFF tau a d rem (s + 1) + (d - a) * optPairFF tau a d rem s
    let qX1 := d * ((a * d - a * a) * phi tau a d rem (s + 1) + (d * d - a * d) * phi tau a d rem s)
    max qBase qX1

theorem optPairFF_le_phi (tau a d : Nat) (had : a ≤ d) (rem s : Nat) :
    optPairFF tau a d rem s ≤ (d * d - a * a) * phi tau a d rem s := by
  induction rem generalizing s with
  | zero =>
    simp only [optPairFF, phi]
    split <;> simp
  | succ r ih =>
    simp only [optPairFF]
    apply Nat.max_le.mpr
    constructor
    · have h1 := Nat.mul_le_mul_left a (ih (s + 1))
      have h2 := Nat.mul_le_mul_left (d - a) (ih s)
      have hsum : a * ((d * d - a * a) * phi tau a d r (s + 1)) +
          (d - a) * ((d * d - a * a) * phi tau a d r s) =
          (d * d - a * a) * phi tau a d (r + 1) s := by
        simp only [phi]
        rw [Nat.mul_add]
        have ha : a * ((d * d - a * a) * phi tau a d r (s + 1)) =
            (d * d - a * a) * (a * phi tau a d r (s + 1)) := by ac_rfl
        have hb : (d - a) * ((d * d - a * a) * phi tau a d r s) =
            (d * d - a * a) * ((d - a) * phi tau a d r s) := by ac_rfl
        rw [ha, hb]
      omega
    · have hmono := phi_mono tau a d r s
      have haa : a * a ≤ a * d := Nat.mul_le_mul_left a had
      have had_dd : a * d ≤ d * d := Nat.mul_le_mul_right d had
      have hdd_aa : a * a ≤ d * d := Nat.le_trans haa had_dd
      let p1 := phi tau a d r (s + 1)
      let p0 := phi tau a d r s
      have h_int : ((d * ((a * d - a * a) * p1 + (d * d - a * d) * p0) : Nat) : Int) ≤
          (((d * d - a * a) * (a * p1 + (d - a) * p0) : Nat) : Int) := by
        have had_i : (a : Int) ≤ (d : Int) := Int.ofNat_le.mpr had
        have haa_i : (a : Int) * (a : Int) ≤ (a : Int) * (d : Int) := by
          have := Int.ofNat_le.mpr haa
          simpa [Int.natCast_mul] using this
        have had_dd_i : (a : Int) * (d : Int) ≤ (d : Int) * (d : Int) := by
          have := Int.ofNat_le.mpr had_dd
          simpa [Int.natCast_mul] using this
        have hdd_aa_i : (a : Int) * (a : Int) ≤ (d : Int) * (d : Int) := Int.le_trans haa_i had_dd_i
        have hda : ((d - a : Nat) : Int) = (d : Int) - (a : Int) := by omega
        have hada : ((a * d - a * a : Nat) : Int) = (a : Int) * (d : Int) - (a : Int) * (a : Int) := by
          have hle : ((a * a : Nat) : Int) ≤ ((a * d : Nat) : Int) := Int.ofNat_le.mpr haa
          have h1 : ((a * d - a * a : Nat) : Int) = ((a * d : Nat) : Int) - ((a * a : Nat) : Int) := by omega
          simpa [Int.natCast_mul] using h1
        have hdad : ((d * d - a * d : Nat) : Int) = (d : Int) * (d : Int) - (a : Int) * (d : Int) := by
          have hle : ((a * d : Nat) : Int) ≤ ((d * d : Nat) : Int) := Int.ofNat_le.mpr had_dd
          have h1 : ((d * d - a * d : Nat) : Int) = ((d * d : Nat) : Int) - ((a * d : Nat) : Int) := by omega
          simpa [Int.natCast_mul] using h1
        have hda2 : ((d * d - a * a : Nat) : Int) = (d : Int) * (d : Int) - (a : Int) * (a : Int) := by
          have hle : ((a * a : Nat) : Int) ≤ ((d * d : Nat) : Int) := Int.ofNat_le.mpr hdd_aa
          have h1 : ((d * d - a * a : Nat) : Int) = ((d * d : Nat) : Int) - ((a * a : Nat) : Int) := by omega
          simpa [Int.natCast_mul] using h1
        have hge : 0 ≤ (a : Int) * (a : Int) * ((d : Int) - (a : Int)) * ((p1 : Int) - (p0 : Int)) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg a)) (by omega)) (by omega)
        -- Expand: RHS - LHS = a * a * (d - a) * (p1 - p0)
        have hdiff_id :
            (((d * d - a * a : Nat) : Int) * ((a : Int) * (p1 : Int) + ((d - a : Nat) : Int) * (p0 : Int))) -
            ((d : Int) * (((a * d - a * a : Nat) : Int) * (p1 : Int) + ((d * d - a * d : Nat) : Int) * (p0 : Int))) =
            (a : Int) * (a : Int) * ((d : Int) - (a : Int)) * ((p1 : Int) - (p0 : Int)) := by
          rw [hda, hada, hdad, hda2]
          -- Both sides are polynomials in a, d, p1, p0:
          have hc1 : ((d : Int) * (d : Int) - (a : Int) * (a : Int)) * (a : Int) -
              (d : Int) * ((a : Int) * (d : Int) - (a : Int) * (a : Int)) =
              (a : Int) * (a : Int) * ((d : Int) - (a : Int)) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
            have : (d : Int) * (d : Int) * (a : Int) = (d : Int) * ((a : Int) * (d : Int)) := by ac_rfl
            have : (d : Int) * ((a : Int) * (a : Int)) = (a : Int) * (a : Int) * (d : Int) := by ac_rfl
            omega
          have hc0 : (d : Int) * ((d : Int) * (d : Int) - (a : Int) * (d : Int)) -
              ((d : Int) * (d : Int) - (a : Int) * (a : Int)) * ((d : Int) - (a : Int)) =
              (a : Int) * (a : Int) * ((d : Int) - (a : Int)) := by
            rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
            have e1 : (d : Int) * ((d : Int) * (d : Int)) = (d : Int) * (d : Int) * (d : Int) := by ac_rfl
            have e2 : (d : Int) * ((a : Int) * (d : Int)) = (d : Int) * (d : Int) * (a : Int) := by ac_rfl
            rw [e1, e2]
            omega
          rw [Int.mul_add, Int.mul_add]
          have k1 : ((d : Int) * (d : Int) - (a : Int) * (a : Int)) * ((a : Int) * (p1 : Int)) =
              (((d : Int) * (d : Int) - (a : Int) * (a : Int)) * (a : Int)) * (p1 : Int) := by ac_rfl
          have k2 : ((d : Int) * (d : Int) - (a : Int) * (a : Int)) * (((d : Int) - (a : Int)) * (p0 : Int)) =
              (((d : Int) * (d : Int) - (a : Int) * (a : Int)) * ((d : Int) - (a : Int))) * (p0 : Int) := by ac_rfl
          have k3 : (d : Int) * (((a : Int) * (d : Int) - (a : Int) * (a : Int)) * (p1 : Int)) =
              ((d : Int) * ((a : Int) * (d : Int) - (a : Int) * (a : Int))) * (p1 : Int) := by ac_rfl
          have k4 : (d : Int) * (((d : Int) * (d : Int) - (a : Int) * (d : Int)) * (p0 : Int)) =
              ((d : Int) * ((d : Int) * (d : Int) - (a : Int) * (d : Int))) * (p0 : Int) := by ac_rfl
          rw [k1, k2, k3, k4]
          have hp1_diff : ((d : Int) * (d : Int) - (a : Int) * (a : Int)) * (a : Int) * (p1 : Int) -
              (d : Int) * ((a : Int) * (d : Int) - (a : Int) * (a : Int)) * (p1 : Int) =
              ((a : Int) * (a : Int) * ((d : Int) - (a : Int))) * (p1 : Int) := by
            rw [← Int.sub_mul, hc1]
          have hp0_diff : (d : Int) * ((d : Int) * (d : Int) - (a : Int) * (d : Int)) * (p0 : Int) -
              ((d : Int) * (d : Int) - (a : Int) * (a : Int)) * ((d : Int) - (a : Int)) * (p0 : Int) =
              ((a : Int) * (a : Int) * ((d : Int) - (a : Int))) * (p0 : Int) := by
            rw [← Int.sub_mul, hc0]
          have hp1_e : ((d : Int) * (d : Int) - (a : Int) * (a : Int)) * (a : Int) * (p1 : Int) =
              ((d : Int) * ((a : Int) * (d : Int) - (a : Int) * (a : Int))) * (p1 : Int) +
              ((a : Int) * (a : Int) * ((d : Int) - (a : Int))) * (p1 : Int) := by
            rw [← hp1_diff]; omega
          have hp0_e : ((d : Int) * ((d : Int) * (d : Int) - (a : Int) * (d : Int))) * (p0 : Int) =
              ((d : Int) * (d : Int) - (a : Int) * (a : Int)) * ((d : Int) - (a : Int)) * (p0 : Int) +
              ((a : Int) * (a : Int) * ((d : Int) - (a : Int))) * (p0 : Int) := by
            rw [← hp0_diff]; omega
          have hrhs_sub : (a : Int) * (a : Int) * ((d : Int) - (a : Int)) * ((p1 : Int) - (p0 : Int)) =
              ((a : Int) * (a : Int) * ((d : Int) - (a : Int))) * (p1 : Int) -
              ((a : Int) * (a : Int) * ((d : Int) - (a : Int))) * (p0 : Int) :=
            Int.mul_sub _ (p1 : Int) (p0 : Int)
          rw [hp1_e, hp0_e, hrhs_sub]
          omega
        have hsub : 0 ≤ (((d * d - a * a : Nat) : Int) * ((a : Int) * (p1 : Int) + ((d - a : Nat) : Int) * (p0 : Int))) -
            ((d : Int) * (((a * d - a * a : Nat) : Int) * (p1 : Int) + ((d * d - a * d : Nat) : Int) * (p0 : Int))) := by
          rw [hdiff_id]; exact hge
        simp only [Int.natCast_mul, Int.natCast_add] at hsub ⊢
        omega
      simp only [phi]
      have h_nat : d * ((a * d - a * a) * p1 + (d * d - a * d) * p0) ≤
          (d * d - a * a) * (a * p1 + (d - a) * p0) := by
        apply Int.ofNat_le.mp
        simpa [Int.natCast_mul, Int.natCast_add] using h_int
      exact h_nat

def optPairTFT (tau a d : Nat) : Nat → Nat → Nat
  | 0, s => if tau ≤ s then 1 else 0
  | rem + 1, s =>
    let qBase := a * optPairTFT tau a d rem (s + 1) + (d - a) * optPairTFT tau a d rem s
    let qX1 := d * phi tau a d rem (s + 1)
    max qBase qX1

theorem optPairTFT_le (tau a d : Nat) (had : a ≤ d) (r s : Nat) :
    optPairTFT tau a d (r + 1) s ≤ d * phi tau a d r (s + 1) := by
  induction r generalizing s with
  | zero =>
    simp only [optPairTFT, phi]
    apply Nat.max_le.mpr
    constructor
    · have h1 : (if tau ≤ s + 1 then 1 else 0) ≥ (if tau ≤ s then 1 else 0) := by
        split <;> split <;> omega
      have hsum : a * (if tau ≤ s + 1 then 1 else 0) + (d - a) * (if tau ≤ s then 1 else 0) ≤
          a * (if tau ≤ s + 1 then 1 else 0) + (d - a) * (if tau ≤ s + 1 then 1 else 0) := by
        have := Nat.mul_le_mul_left (d - a) h1
        omega
      have hrhs : a * (if tau ≤ s + 1 then 1 else 0) + (d - a) * (if tau ≤ s + 1 then 1 else 0) =
          d * (if tau ≤ s + 1 then 1 else 0) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' had]
      exact Nat.le_trans hsum (Nat.le_of_eq hrhs)
    · exact Nat.le_refl _
  | succ r' ih =>
    simp only [optPairTFT]
    apply Nat.max_le.mpr
    constructor
    · have h1 := Nat.mul_le_mul_left a (ih (s + 1))
      have h2 := Nat.mul_le_mul_left (d - a) (ih s)
      have hsum : a * (d * phi tau a d r' (s + 1 + 1)) + (d - a) * (d * phi tau a d r' (s + 1)) =
          d * phi tau a d (r' + 1) (s + 1) := by
        simp only [phi]
        rw [Nat.mul_add]
        have ha : a * (d * phi tau a d r' (s + 1 + 1)) = d * (a * phi tau a d r' (s + 1 + 1)) := by ac_rfl
        have hb : (d - a) * (d * phi tau a d r' (s + 1)) = d * ((d - a) * phi tau a d r' (s + 1)) := by ac_rfl
        rw [ha, hb]
      exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq hsum)
    · exact Nat.le_refl _

def optPairFTT (tau a d : Nat) : Nat → Nat → Nat
  | 0, s => if tau ≤ s then 1 else 0
  | rem + 1, s =>
    let qBase := a * optPairFTT tau a d rem (s + 1) + (d - a) * optPairFTT tau a d rem s
    let qX0 := a * phi tau a d rem (s + 1) + (d - a) * phi tau a d rem s
    max qBase qX0

theorem optPairFTT_le_phi (tau a d : Nat) (rem s : Nat) :
    optPairFTT tau a d rem s ≤ phi tau a d rem s := by
  induction rem generalizing s with
  | zero => simp [optPairFTT, phi]
  | succ r ih =>
    simp only [optPairFTT, phi]
    apply Nat.max_le.mpr
    constructor
    · have h1 := Nat.mul_le_mul_left a (ih (s + 1))
      have h2 := Nat.mul_le_mul_left (d - a) (ih s)
      omega
    · exact Nat.le_refl _

def optPairFTF (tau a d : Nat) : Nat → Nat → Nat
  | 0, s => if tau ≤ s then 1 else 0
  | rem + 1, s =>
    let qBase := a * optPairFTF tau a d rem (s + 1) + (d - a) * optPairFTF tau a d rem s
    let qX0 := d * phi tau a d rem s
    max qBase qX0

theorem optPairFTF_le_phi (tau a d : Nat) (had : a ≤ d) (rem s : Nat) :
    optPairFTF tau a d rem s ≤ phi tau a d rem s := by
  induction rem generalizing s with
  | zero => simp [optPairFTF, phi]
  | succ r ih =>
    simp only [optPairFTF, phi]
    apply Nat.max_le.mpr
    constructor
    · have h1 := Nat.mul_le_mul_left a (ih (s + 1))
      have h2 := Nat.mul_le_mul_left (d - a) (ih s)
      omega
    · have hmono := phi_mono tau a d r s
      have hm : a * phi tau a d r s + (d - a) * phi tau a d r s ≤
          a * phi tau a d r (s + 1) + (d - a) * phi tau a d r s := by
        have := Nat.mul_le_mul_left a hmono
        omega
      have hlhs : a * phi tau a d r s + (d - a) * phi tau a d r s = d * phi tau a d r s := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' had]
      exact Nat.le_trans (Nat.le_of_eq hlhs.symm) hm

def optPair00 (tau a d : Nat) : Nat → Nat → Nat
  | 0, s => if tau ≤ s then d * d else 0
  | rem + 1, s =>
    let qBase := a * optPair00 tau a d rem (s + 1) + (d - a) * optPair00 tau a d rem s
    let qX1 := d * d * (a * optPairFTT tau a d rem (s + 1) + (d - a) * optPairFTF tau a d rem s)
    let qX0 := d * (a * a * optPairTFT tau a d rem (s + 1) + optPairFF tau a d rem s)
    max qBase (max qX1 qX0)

theorem optPair00_le_phi (tau a d : Nat) (had : a ≤ d) (rem s : Nat) :
    optPair00 tau a d rem s ≤ (d * d) * phi tau a d rem s := by
  induction rem generalizing s with
  | zero =>
    simp only [optPair00, phi]
    split <;> simp
  | succ r ih =>
    simp only [optPair00]
    apply Nat.max_le.mpr
    constructor
    · have h1 := Nat.mul_le_mul_left a (ih (s + 1))
      have h2 := Nat.mul_le_mul_left (d - a) (ih s)
      have hsum : a * ((d * d) * phi tau a d r (s + 1)) + (d - a) * ((d * d) * phi tau a d r s) =
          (d * d) * phi tau a d (r + 1) s := by
        simp only [phi]
        rw [Nat.mul_add]
        have ha : a * ((d * d) * phi tau a d r (s + 1)) = (d * d) * (a * phi tau a d r (s + 1)) := by ac_rfl
        have hb : (d - a) * ((d * d) * phi tau a d r s) = (d * d) * ((d - a) * phi tau a d r s) := by ac_rfl
        rw [ha, hb]
      omega
    · apply Nat.max_le.mpr
      constructor
      · have hftt := Nat.mul_le_mul_left a (optPairFTT_le_phi tau a d r (s + 1))
        have hftf := Nat.mul_le_mul_left (d - a) (optPairFTF_le_phi tau a d had r s)
        have hsum : a * optPairFTT tau a d r (s + 1) + (d - a) * optPairFTF tau a d r s ≤
            phi tau a d (r + 1) s := by
          simp only [phi]
          omega
        have hmul := Nat.mul_le_mul_left (d * d) hsum
        simpa [Nat.mul_assoc] using hmul
      · cases r with
        | zero =>
          simp only [optPairTFT, optPairFF, phi]
          have haa : a * a ≤ a * d := Nat.mul_le_mul_left a had
          have haa_dd : a * a ≤ d * d := Nat.mul_le_mul had had
          by_cases h1 : tau ≤ s + 1
          · by_cases h0 : tau ≤ s
            · simp only [h1, h0, ↓reduceIte, Nat.mul_one]
              have hsum : a * a + (d * d - a * a) = d * d := Nat.add_sub_cancel' haa_dd
              rw [hsum]
              have hrhs : a * 1 + (d - a) * 1 = d := by
                rw [Nat.mul_one, Nat.mul_one, Nat.add_sub_cancel' had]
              have hcomm : d * (d * d) = (d * d) * (a + (d - a)) := by
                rw [Nat.add_sub_cancel' had]; ac_rfl
              exact Nat.le_of_eq hcomm
            · simp only [h1, h0, ↓reduceIte, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
              have hmul : d * (a * a) ≤ d * (a * d) := Nat.mul_le_mul_left d haa
              have hcomm : d * (a * d) = (d * d) * a := by ac_rfl
              exact Nat.le_trans hmul (Nat.le_of_eq hcomm)
          · have h0 : ¬ (tau ≤ s) := by omega
            simp [h1, h0]
        | succ r' =>
          have htft := Nat.mul_le_mul_left (a * a) (optPairTFT_le tau a d had r' (s + 1))
          have hff := optPairFF_le_phi tau a d had (r' + 1) s
          have hcore : a * a * (d * phi tau a d r' (s + 2)) +
              (d * d - a * a) * phi tau a d (r' + 1) s ≤
              d * phi tau a d (r' + 2) s := by
            let p2 := phi tau a d r' (s + 2)
            let p1 := phi tau a d r' (s + 1)
            let p0 := phi tau a d r' s
            have hmono := phi_mono tau a d r' s
            have hp1_eq : phi tau a d (r' + 1) s = a * p1 + (d - a) * p0 := rfl
            have hp2_eq : phi tau a d (r' + 2) s =
                a * (a * p2 + (d - a) * p1) + (d - a) * (a * p1 + (d - a) * p0) := rfl
            have haa_dd : a * a ≤ d * d := Nat.mul_le_mul had had
            let x : Int := (d : Int) - (a : Int)
            have hx_nn : 0 ≤ x := by omega
            have h_int : ((a * a * (d * p2) + (d * d - a * a) * phi tau a d (r' + 1) s : Nat) : Int) ≤
                ((d * phi tau a d (r' + 2) s : Nat) : Int) := by
              have hp1_i : (phi tau a d (r' + 1) s : Int) = (a : Int) * (p1 : Int) + x * (p0 : Int) := by
                rw [hp1_eq]
                have hda : ((d - a : Nat) : Int) = x := by omega
                simp [Int.natCast_add, Int.natCast_mul, hda]
              have hp2_i : (phi tau a d (r' + 2) s : Int) =
                  (a : Int) * ((a : Int) * (p2 : Int) + x * (p1 : Int)) +
                  x * ((a : Int) * (p1 : Int) + x * (p0 : Int)) := by
                rw [hp2_eq]
                have hda : ((d - a : Nat) : Int) = x := by omega
                simp [Int.natCast_add, Int.natCast_mul, hda]
              have hsub_i : ((d * d - a * a : Nat) : Int) = x * ((a : Int) + (d : Int)) := by
                have hle : ((a * a : Nat) : Int) ≤ ((d * d : Nat) : Int) := Int.ofNat_le.mpr haa_dd
                have hle' : (a : Int) * (a : Int) ≤ (d : Int) * (d : Int) := by
                  simpa [Int.natCast_mul] using hle
                have hda : (d : Int) * (d : Int) - (a : Int) * (a : Int) =
                    ((d : Int) - (a : Int)) * ((a : Int) + (d : Int)) := by
                  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (d : Int) (a : Int)]
                  omega
                have hcast : ((d * d - a * a : Nat) : Int) = (d : Int) * (d : Int) - (a : Int) * (a : Int) := by
                  have : ((d * d - a * a : Nat) : Int) = ((d * d : Nat) : Int) - ((a * a : Nat) : Int) := by omega
                  simpa [Int.natCast_mul] using this
                rw [hcast, hda]
              have hc1 : (d : Int) * ((a : Int) * x + x * (a : Int)) -
                  x * ((a : Int) + (d : Int)) * (a : Int) = (a : Int) * (x * x) := by
                have e1 : (d : Int) * ((a : Int) * x + x * (a : Int)) = 2 * (d : Int) * (a : Int) * x := by
                  rw [Int.mul_add]
                  have s1 : (d : Int) * ((a : Int) * x) = (d : Int) * (a : Int) * x := by ac_rfl
                  have s2 : (d : Int) * (x * (a : Int)) = (d : Int) * (a : Int) * x := by ac_rfl
                  have s3 : 2 * (d : Int) * (a : Int) * x = 2 * ((d : Int) * (a : Int) * x) := by ac_rfl
                  rw [s1, s2, s3, Int.two_mul]
                have e2 : x * ((a : Int) + (d : Int)) * (a : Int) = ((a : Int) + (d : Int)) * (a : Int) * x := by ac_rfl
                have hfac : 2 * (d : Int) * (a : Int) * x - ((a : Int) + (d : Int)) * (a : Int) * x =
                    (2 * (d : Int) - ((a : Int) + (d : Int))) * ((a : Int) * x) := by
                  rw [Int.sub_mul]
                  have f1 : 2 * (d : Int) * ((a : Int) * x) = 2 * (d : Int) * (a : Int) * x := by ac_rfl
                  have f2 : ((a : Int) + (d : Int)) * ((a : Int) * x) = ((a : Int) + (d : Int)) * (a : Int) * x := by ac_rfl
                  rw [f1, f2]
                rw [e1, e2, hfac]
                have hx_eq : 2 * (d : Int) - ((a : Int) + (d : Int)) = x := by omega
                rw [hx_eq]
                ac_rfl
              have hc0 : x * ((a : Int) + (d : Int)) * x - (d : Int) * (x * x) = (a : Int) * (x * x) := by
                have e1 : x * ((a : Int) + (d : Int)) * x = ((a : Int) + (d : Int)) * (x * x) := by ac_rfl
                rw [e1, ← Int.sub_mul]
                have : (a : Int) + (d : Int) - (d : Int) = (a : Int) := by omega
                rw [this]
              have hge : 0 ≤ (a : Int) * (x * x) * ((p1 : Int) - (p0 : Int)) :=
                Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg a) (Int.mul_nonneg hx_nn hx_nn)) (by omega)
              have h_exp_lhs : ((a * a * (d * p2) + (d * d - a * a) * phi tau a d (r' + 1) s : Nat) : Int) =
                  (a : Int) * (a : Int) * ((d : Int) * (p2 : Int)) +
                  (x * ((a : Int) + (d : Int)) * (a : Int)) * (p1 : Int) +
                  (x * ((a : Int) + (d : Int)) * x) * (p0 : Int) := by
                rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
                  hp1_i, hsub_i, Int.mul_add]
                have k1 : x * ((a : Int) + (d : Int)) * ((a : Int) * (p1 : Int)) =
                    (x * ((a : Int) + (d : Int)) * (a : Int)) * (p1 : Int) := by ac_rfl
                have k2 : x * ((a : Int) + (d : Int)) * (x * (p0 : Int)) =
                    (x * ((a : Int) + (d : Int)) * x) * (p0 : Int) := by ac_rfl
                rw [k1, k2]; omega
              have h_exp_rhs : ((d * phi tau a d (r' + 2) s : Nat) : Int) =
                  (a : Int) * (a : Int) * ((d : Int) * (p2 : Int)) +
                  ((d : Int) * ((a : Int) * x + x * (a : Int))) * (p1 : Int) +
                  ((d : Int) * (x * x)) * (p0 : Int) := by
                rw [Int.natCast_mul, hp2_i, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
                have fp2 : (d : Int) * ((a : Int) * ((a : Int) * (p2 : Int))) =
                    (a : Int) * (a : Int) * ((d : Int) * (p2 : Int)) := by ac_rfl
                have fp1a : (d : Int) * ((a : Int) * (x * (p1 : Int))) =
                    ((d : Int) * ((a : Int) * x)) * (p1 : Int) := by ac_rfl
                have fp1b : (d : Int) * (x * ((a : Int) * (p1 : Int))) =
                    ((d : Int) * (x * (a : Int))) * (p1 : Int) := by ac_rfl
                have fp1sum : ((d : Int) * ((a : Int) * x)) * (p1 : Int) + ((d : Int) * (x * (a : Int))) * (p1 : Int) =
                    ((d : Int) * ((a : Int) * x + x * (a : Int))) * (p1 : Int) := by
                  rw [← Int.add_mul, ← Int.mul_add]
                have fp0 : (d : Int) * (x * (x * (p0 : Int))) = ((d : Int) * (x * x)) * (p0 : Int) := by ac_rfl
                rw [fp2, fp1a, fp1b, fp0, ← fp1sum]
                omega
              have hfin : (a : Int) * (x * x) * ((p1 : Int) - (p0 : Int)) =
                  ((d : Int) * ((a : Int) * x + x * (a : Int)) * (p1 : Int) - x * ((a : Int) + (d : Int)) * (a : Int) * (p1 : Int)) -
                  (x * ((a : Int) + (d : Int)) * x * (p0 : Int) - (d : Int) * (x * x) * (p0 : Int)) := by
                rw [Int.mul_sub ((a : Int) * (x * x)) (p1 : Int) (p0 : Int)]
                have h1 : (a : Int) * (x * x) * (p1 : Int) =
                    (d : Int) * ((a : Int) * x + x * (a : Int)) * (p1 : Int) - x * ((a : Int) + (d : Int)) * (a : Int) * (p1 : Int) := by
                  rw [← hc1, Int.sub_mul _ _ (p1 : Int)]
                have h0 : (a : Int) * (x * x) * (p0 : Int) =
                    x * ((a : Int) + (d : Int)) * x * (p0 : Int) - (d : Int) * (x * x) * (p0 : Int) := by
                  rw [← hc0, Int.sub_mul _ _ (p0 : Int)]
                rw [h1, h0]
              rw [hfin] at hge
              rw [h_exp_lhs, h_exp_rhs]
              omega
            exact Int.ofNat_le.mp h_int
          have hstep : a * a * optPairTFT tau a d (r' + 1) (s + 1) + optPairFF tau a d (r' + 1) s ≤
              d * phi tau a d (r' + 2) s := by
            have : s + 1 + 1 = s + 2 := by omega
            rw [this] at htft
            exact Nat.le_trans (Nat.add_le_add htft hff) hcore
          have hmul := Nat.mul_le_mul_left d hstep
          have hcomm : d * (d * phi tau a d (r' + 2) s) = (d * d) * phi tau a d (r' + 2) s := by ac_rfl
          exact Nat.le_trans hmul (Nat.le_of_eq hcomm)

def evalPairCPS {U : Type} [DecidableEq U] (S : List U) (x0 x1 : U) (a d tau : Nat) :
    Nat → Bool → Bool → Bool → Bool → List (U × Bool) → Nat → QueryTree U Unit → Nat
  | rem, qa, qb, ya, _yb, _cache, s, .done () =>
    let scale := if qa && qb then d ^ rem
      else if qa then (if ya then d ^ rem else (d * d - a * a) * d ^ rem)
      else if qb then d ^ rem
      else (d * d) * d ^ rem
    if tau ≤ s then scale else 0
  | 0, qa, qb, ya, _yb, _cache, s, .ask _ _ =>
    let scale := if qa && qb then 1
      else if qa then (if ya then 1 else d * d - a * a)
      else if qb then 1
      else d * d
    if tau ≤ s then scale else 0
  | rem + 1, qa, qb, ya, yb, cache, s, .ask x next =>
    if x ∈ S then
      evalPairCPS S x0 x1 a d tau (rem + 1) qa qb ya yb cache s (next true)
    else
      match lookupCache x cache with
      | some b =>
        evalPairCPS S x0 x1 a d tau (rem + 1) qa qb ya yb cache s (next b)
      | none =>
        if x = x0 then
          if qa then
            evalPairCPS S x0 x1 a d tau (rem + 1) qa qb ya yb cache s (next ya)
          else if qb then
            if yb then
              a * evalPairCPS S x0 x1 a d tau rem true true true true ((x, true) :: cache) (s + 1) (next true) +
              (d - a) * evalPairCPS S x0 x1 a d tau rem true true false true ((x, false) :: cache) s (next false)
            else
              d * evalPairCPS S x0 x1 a d tau rem true true false false ((x, false) :: cache) s (next false)
          else
            d * (a * a * evalPairCPS S x0 x1 a d tau rem true false true false ((x, true) :: cache) (s + 1) (next true) +
              evalPairCPS S x0 x1 a d tau rem true false false false ((x, false) :: cache) s (next false))
        else if x = x1 then
          if qb then
            evalPairCPS S x0 x1 a d tau (rem + 1) qa qb ya yb cache s (next yb)
          else if qa then
            if ya then
              d * evalPairCPS S x0 x1 a d tau rem true true true true ((x, true) :: cache) (s + 1) (next true)
            else
              d * ((a * d - a * a) * evalPairCPS S x0 x1 a d tau rem true true false true ((x, true) :: cache) (s + 1) (next true) +
                (d * d - a * d) * evalPairCPS S x0 x1 a d tau rem true true false false ((x, false) :: cache) s (next false))
          else
            d * d * (a * evalPairCPS S x0 x1 a d tau rem false true false true ((x, true) :: cache) (s + 1) (next true) +
              (d - a) * evalPairCPS S x0 x1 a d tau rem false true false false ((x, false) :: cache) s (next false))
        else
          a * evalPairCPS S x0 x1 a d tau rem qa qb ya yb ((x, true) :: cache) (s + 1) (next true) +
          (d - a) * evalPairCPS S x0 x1 a d tau rem qa qb ya yb ((x, false) :: cache) s (next false)

theorem evalPairCPS_le_dp {U : Type} [DecidableEq U] (S : List U) (x0 x1 : U)
    (hx01 : x0 ≠ x1) (a d tau : Nat) (had : a ≤ d) (t : QueryTree U Unit) :
    ∀ rem qa qb ya yb cache s,
      (qa = true → x0 ∈ cache.map Prod.fst) →
      (qb = true → x1 ∈ cache.map Prod.fst) →
      evalPairCPS S x0 x1 a d tau rem qa qb ya yb cache s t ≤
      (if qa && qb then phi tau a d rem s
       else if qa then (if ya then optPairTFT tau a d rem s else optPairFF tau a d rem s)
       else if qb then (if yb then optPairFTT tau a d rem s else optPairFTF tau a d rem s)
       else optPair00 tau a d rem s) := by
  induction t with
  | done u =>
    cases u
    intro rem qa qb ya yb cache s _ _
    simp only [evalPairCPS]
    cases qa <;> cases qb <;> simp only [Bool.false_and, Bool.true_and, ↓reduceIte]
    · -- F, F: (d*d)*d^rem vs optPair00
      have h : (if tau ≤ s then d * d * d ^ rem else 0) ≤ optPair00 tau a d rem s := by
        induction rem generalizing s with
        | zero => simp [optPair00]
        | succ r ih =>
          simp only [optPair00, Nat.pow_succ]
          apply Nat.le_trans _ (Nat.le_max_left _ _)
          have h1 := ih (s + 1)
          have h2 := ih s
          by_cases hs : tau ≤ s
          · have hs1 : tau ≤ s + 1 := by omega
            simp only [hs, hs1, ↓reduceIte] at h1 h2 ⊢
            have hmul : a * (d * d * d ^ r) + (d - a) * (d * d * d ^ r) = d * d * (d ^ r * d) := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' had]; ac_rfl
            have hadd := Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h2)
            exact Nat.le_trans (Nat.le_of_eq hmul.symm) hadd
          · simp [hs]
      exact h
    · -- F, T
      cases yb
      · have h : (if tau ≤ s then d ^ rem else 0) ≤ optPairFTF tau a d rem s := by
          induction rem generalizing s with
          | zero => simp [optPairFTF]
          | succ r ih =>
            simp only [optPairFTF, Nat.pow_succ]
            apply Nat.le_trans _ (Nat.le_max_right _ _)
            by_cases hs : tau ≤ s
            · simp only [hs, ↓reduceIte]
              have hsat := phi_sat tau a d had r s hs
              rw [hsat, Nat.mul_comm]
              exact Nat.le_refl _
            · simp [hs]
        exact h
      · have h : (if tau ≤ s then d ^ rem else 0) ≤ optPairFTT tau a d rem s := by
          induction rem generalizing s with
          | zero => simp [optPairFTT]
          | succ r ih =>
            simp only [optPairFTT, Nat.pow_succ]
            apply Nat.le_trans _ (Nat.le_max_right _ _)
            by_cases hs : tau ≤ s
            · have hs1 : tau ≤ s + 1 := by omega
              simp only [hs, ↓reduceIte]
              rw [phi_sat tau a d had r (s + 1) hs1, phi_sat tau a d had r s hs]
              rw [← Nat.add_mul, Nat.add_sub_cancel' had, Nat.mul_comm]
              exact Nat.le_refl _
            · simp [hs]
        exact h
    · -- T, F
      cases ya
      · have h : (if tau ≤ s then (d * d - a * a) * d ^ rem else 0) ≤ optPairFF tau a d rem s := by
          induction rem generalizing s with
          | zero => simp [optPairFF]
          | succ r ih =>
            simp only [optPairFF, Nat.pow_succ]
            apply Nat.le_trans _ (Nat.le_max_left _ _)
            have h1 := ih (s + 1)
            have h2 := ih s
            by_cases hs : tau ≤ s
            · have hs1 : tau ≤ s + 1 := by omega
              simp only [hs, hs1, ↓reduceIte] at h1 h2 ⊢
              have hmul : a * ((d * d - a * a) * d ^ r) + (d - a) * ((d * d - a * a) * d ^ r) =
                  (d * d - a * a) * (d ^ r * d) := by
                rw [← Nat.add_mul, Nat.add_sub_cancel' had]; ac_rfl
              have hadd := Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h2)
              exact Nat.le_trans (Nat.le_of_eq hmul.symm) hadd
            · simp [hs]
        exact h
      · have h : (if tau ≤ s then d ^ rem else 0) ≤ optPairTFT tau a d rem s := by
          induction rem generalizing s with
          | zero => simp [optPairTFT]
          | succ r ih =>
            simp only [optPairTFT, Nat.pow_succ]
            apply Nat.le_trans _ (Nat.le_max_right _ _)
            by_cases hs : tau ≤ s
            · have hs1 : tau ≤ s + 1 := by omega
              simp only [hs, ↓reduceIte]
              rw [phi_sat tau a d had r (s + 1) hs1, Nat.mul_comm]
              exact Nat.le_refl _
            · simp [hs]
        exact h
    · -- T, T
      by_cases hs : tau ≤ s
      · simp only [hs, ↓reduceIte, phi_sat tau a d had rem s hs, Nat.le_refl]
      · simp [hs]
  | ask x next ih =>
    intro rem qa qb ya yb cache s hqa hqb
    cases rem with
    | zero =>
      simp only [evalPairCPS]
      cases qa <;> cases qb <;> simp [optPair00, optPairFTF, optPairFTT, optPairFF, optPairTFT, phi] <;>
        (try cases ya) <;> (try cases yb) <;> split <;> simp
    | succ r =>
      simp only [evalPairCPS]
      by_cases hxS : x ∈ S
      · simp only [hxS, ↓reduceIte]
        exact ih true (r + 1) qa qb ya yb cache s hqa hqb
      · simp only [hxS, ↓reduceIte]
        cases hlook : lookupCache x cache with
        | some b =>
          exact ih b (r + 1) qa qb ya yb cache s hqa hqb
        | none =>
          have hxCache : x ∉ cache.map Prod.fst := lookupCache_none_not_mem x cache hlook
          by_cases hx0 : x = x0
          · subst hx0
            have hqa_f : qa = false := by
              cases qa with
              | false => rfl
              | true => exact False.elim (hxCache (hqa rfl))
            subst hqa_f
            simp only [↓reduceIte, Bool.false_and]
            cases qb with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have htft := ih true r true false true false ((x, true) :: cache) (s + 1)
                (fun _ => by simp) (fun h => by contradiction)
              have hff := ih false r true false false false ((x, false) :: cache) s
                (fun _ => by simp) (fun h => by contradiction)
              simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte] at htft hff
              have hcomb : d * (a * a * evalPairCPS S x x1 a d tau r true false true false ((x, true) :: cache) (s + 1) (next true) +
                  evalPairCPS S x x1 a d tau r true false false false ((x, false) :: cache) s (next false)) ≤
                  d * (a * a * optPairTFT tau a d r (s + 1) + optPairFF tau a d r s) := by
                apply Nat.mul_le_mul_left d
                apply Nat.add_le_add (Nat.mul_le_mul_left (a * a) htft) hff
              exact Nat.le_trans hcomb (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            | true =>
              simp only [↓reduceIte]
              have hxb := hqb rfl
              cases yb with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hrec := ih false r true true false false ((x, false) :: cache) s
                  (fun _ => by simp) (fun _ => by simp [hxb])
                simp only [Bool.true_and, ↓reduceIte] at hrec
                have hmul := Nat.mul_le_mul_left d hrec
                exact Nat.le_trans hmul (Nat.le_max_right _ _)
              | true =>
                simp only [↓reduceIte]
                have h1 := ih true r true true true true ((x, true) :: cache) (s + 1)
                  (fun _ => by simp) (fun _ => by simp [hxb])
                have h0 := ih false r true true false true ((x, false) :: cache) s
                  (fun _ => by simp) (fun _ => by simp [hxb])
                simp only [Bool.true_and, ↓reduceIte] at h1 h0
                have hcomb : a * evalPairCPS S x x1 a d tau r true true true true ((x, true) :: cache) (s + 1) (next true) +
                    (d - a) * evalPairCPS S x x1 a d tau r true true false true ((x, false) :: cache) s (next false) ≤
                    a * phi tau a d r (s + 1) + (d - a) * phi tau a d r s :=
                  Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h0)
                exact Nat.le_trans hcomb (Nat.le_max_right _ _)
          · simp only [hx0, ↓reduceIte]
            by_cases hx1 : x = x1
            · subst hx1
              have hqb_f : qb = false := by
                cases qb with
                | false => rfl
                | true => exact False.elim (hxCache (hqb rfl))
              subst hqb_f
              simp only [↓reduceIte]
              cases qa with
              | false =>
                simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
                have h1 := ih true r false true false true ((x, true) :: cache) (s + 1)
                  (fun h => by contradiction) (fun _ => by simp)
                have h0 := ih false r false true false false ((x, false) :: cache) s
                  (fun h => by contradiction) (fun _ => by simp)
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1 h0
                have hcomb : d * d * (a * evalPairCPS S x0 x a d tau r false true false true ((x, true) :: cache) (s + 1) (next true) +
                    (d - a) * evalPairCPS S x0 x a d tau r false true false false ((x, false) :: cache) s (next false)) ≤
                    d * d * (a * optPairFTT tau a d r (s + 1) + (d - a) * optPairFTF tau a d r s) := by
                  apply Nat.mul_le_mul_left (d * d)
                  exact Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h0)
                exact Nat.le_trans hcomb (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
              | true =>
                simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                have hxa := hqa rfl
                cases ya with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have h1 := ih true r true true false true ((x, true) :: cache) (s + 1)
                    (fun _ => by simp [hxa]) (fun _ => by simp)
                  have h0 := ih false r true true false false ((x, false) :: cache) s
                    (fun _ => by simp [hxa]) (fun _ => by simp)
                  simp only [Bool.true_and, ↓reduceIte] at h1 h0
                  have hcomb : d * ((a * d - a * a) * evalPairCPS S x0 x a d tau r true true false true ((x, true) :: cache) (s + 1) (next true) +
                      (d * d - a * d) * evalPairCPS S x0 x a d tau r true true false false ((x, false) :: cache) s (next false)) ≤
                      d * ((a * d - a * a) * phi tau a d r (s + 1) + (d * d - a * d) * phi tau a d r s) := by
                    apply Nat.mul_le_mul_left d
                    exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h0)
                  exact Nat.le_trans hcomb (Nat.le_max_right _ _)
                | true =>
                  simp only [↓reduceIte]
                  have hrec := ih true r true true true true ((x, true) :: cache) (s + 1)
                    (fun _ => by simp [hxa]) (fun _ => by simp)
                  simp only [Bool.true_and, ↓reduceIte] at hrec
                  have hmul := Nat.mul_le_mul_left d hrec
                  exact Nat.le_trans hmul (Nat.le_max_right _ _)
            · simp only [hx1, ↓reduceIte]
              have h1 := ih true r qa qb ya yb ((x, true) :: cache) (s + 1)
                (fun h => by simp [hqa h]) (fun h => by simp [hqb h])
              have h0 := ih false r qa qb ya yb ((x, false) :: cache) s
                (fun h => by simp [hqa h]) (fun h => by simp [hqb h])
              cases qa <;> cases qb
              · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1 h0 ⊢
                exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h0))
                  (Nat.le_max_left _ _)
              · cases yb
                · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1 h0 ⊢
                  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h0))
                    (Nat.le_max_left _ _)
                · simp only [Bool.false_and, ↓reduceIte] at h1 h0 ⊢
                  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h0))
                    (Nat.le_max_left _ _)
              · cases ya
                · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h1 h0 ⊢
                  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h0))
                    (Nat.le_max_left _ _)
                · simp only [Bool.true_and, ↓reduceIte] at h1 h0 ⊢
                  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h0))
                    (Nat.le_max_left _ _)
              · simp only [Bool.true_and, ↓reduceIte] at h1 h0 ⊢
                exact Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left (d - a) h0)

theorem bpair_exact_cps_dominance {U : Type} [DecidableEq U] (S : List U) (x0 x1 : U)
    (hx01 : x0 ≠ x1) (a d tau q : Nat) (had : a ≤ d) (t : QueryTree U Unit) :
    evalPairCPS S x0 x1 a d tau q false false false false [] 0 t ≤
    (d * d) * binomTailNum tau a d q := by
  have hdp := evalPairCPS_le_dp S x0 x1 hx01 a d tau had t q false false false false [] 0
    (fun h => by contradiction) (fun h => by contradiction)
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hdp
  rw [← phi_zero_eq_binomTail]
  exact Nat.le_trans hdp (optPair00_le_phi tau a d had q 0)

def substPair {U : Type} [DecidableEq U] (x0 x1 : U) (b0 b1 : Bool) : QueryTree U U → QueryTree U U
  | .done z => .done z
  | .ask x next =>
    if x = x0 then substPair x0 x1 b0 b1 (next b0)
    else if x = x1 then substPair x0 x1 b0 b1 (next b1)
    else .ask x (fun b => substPair x0 x1 b0 b1 (next b))

theorem substPair_eval_queried {U : Type} [DecidableEq U] (x0 x1 : U) (b0 b1 : Bool)
    (fb : U → Bool) (t : QueryTree U U) :
    let f' : U → Bool := fun x => if x = x0 then b0 else if x = x1 then b1 else fb x
    evalTree fb (substPair x0 x1 b0 b1 t) = evalTree f' t ∧
    (∀ z, z ∈ queriedElems fb (substPair x0 x1 b0 b1 t) → z ∈ queriedElems f' t) := by
  induction t with
  | done z =>
    simp [substPair, evalTree, queriedElems]
  | ask x next ih =>
    dsimp only
    simp only [substPair]
    by_cases hx0 : x = x0
    · simp only [hx0, ↓reduceIte, evalTree, queriedElems, List.mem_cons]
      have hrec := ih b0
      refine ⟨hrec.1, fun z hz => Or.inr (hrec.2 z hz)⟩
    · simp only [hx0, ↓reduceIte]
      by_cases hx1 : x = x1
      · have hne : x ≠ x0 := hx0
        rw [hx1] at hne
        simp only [hx1, hne, ↓reduceIte, evalTree, queriedElems, List.mem_cons]
        have hrec := ih b1
        refine ⟨hrec.1, fun z hz => Or.inr (hrec.2 z hz)⟩
      · simp only [hx0, hx1, ↓reduceIte, evalTree, queriedElems, List.mem_cons]
        have hrec := ih (fb x)
        refine ⟨hrec.1, fun z hz => ?_⟩
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (hrec.2 z hz')

theorem substPair_validAB {U : Type} [DecidableEq U] (S : List U) (x0 x1 : U) (b0 b1 : Bool)
    (t : QueryTree U U) (hval : ValidABTree S t) :
    ValidABTree S (substPair x0 x1 b0 b1 t) := by
  intro fb
  have hsq := substPair_eval_queried x0 x1 b0 b1 fb t
  have hv := hval (fun x => if x = x0 then b0 else if x = x1 then b1 else fb x)
  rw [hsq.1]
  exact ⟨hv.1, fun hmem => hv.2 (hsq.2 _ hmem)⟩

def pairOnlyHit {U : Type} [DecidableEq U] (x0 x1 : U) (fb : U → Bool)
    (b0 b1 : Bool) (t : QueryTree U U) : Nat :=
  let z := evalTree (fun x => if x = x0 then b0 else if x = x1 then b1 else fb x) t
  if (z = x0 ∧ b0 = true) ∨ (z = x1 ∧ b1 = true) then 1 else 0

theorem pairOnlyHits_bound {U : Type} [DecidableEq U] (x0 x1 : U) (hx01 : x0 ≠ x1)
    (fb : U → Bool) (a d : Nat) (t : QueryTree U U)
    (allowTT allowFT allowFF qa qb : Bool)
    (hTT : allowTT = true →
      let f := fun x => if x = x0 then true else if x = x1 then true else fb x
      (qa = true → evalTree f t ≠ x0) ∧ (qb = true → evalTree f t ≠ x1) ∧ evalTree f t ∉ queriedElems f t)
    (hFT : allowFT = true →
      let f := fun x => if x = x0 then false else if x = x1 then true else fb x
      (qa = true → evalTree f t ≠ x0) ∧ (qb = true → evalTree f t ≠ x1) ∧ evalTree f t ∉ queriedElems f t)
    (hFF : allowFF = true →
      let f := fun x => if x = x0 then false else if x = x1 then false else fb x
      (qa = true → evalTree f t ≠ x0) ∧ (qb = true → evalTree f t ≠ x1) ∧ evalTree f t ∉ queriedElems f t) :
    (if allowTT then a * a else 0) * pairOnlyHit x0 x1 fb true true t +
    (if allowFT then a * d - a * a else 0) * pairOnlyHit x0 x1 fb false true t +
    (if allowFF then d * d - a * d else 0) * pairOnlyHit x0 x1 fb false false t ≤
    if qb then (if qa then 0 else (if allowTT then a * a else 0))
    else (if allowTT then a * a else 0) + (if allowFT then a * d - a * a else 0) := by
  induction t generalizing allowTT allowFT allowFF qa qb with
  | done z =>
    simp only [pairOnlyHit, evalTree]
    by_cases hzx0 : z = x0
    · subst hzx0
      have hne : z ≠ x1 := hx01
      simp only [hne, false_and, or_false, Bool.false_eq_true]
      by_cases hqa : qa = true
      · cases htt : allowTT
        · simp
        · exact False.elim ((hTT htt).1 hqa rfl)
      · have hqaf : qa = false := Bool.eq_false_iff.mpr hqa
        simp only [hqaf, Bool.false_eq_true, ↓reduceIte]
        cases qb <;> simp <;> omega
    · by_cases hzx1 : z = x1
      · subst hzx1
        simp only [hzx0, false_and, true_and, false_or, ↓reduceIte, Bool.false_eq_true,
          Nat.mul_one, Nat.mul_zero, Nat.add_zero]
        by_cases hqb : qb = true
        · have hdisj : allowTT = false ∧ allowFT = false := by
            constructor
            · cases htt : allowTT; rfl; exact False.elim ((hTT htt).2.1 hqb rfl)
            · cases hft : allowFT; rfl; exact False.elim ((hFT hft).2.1 hqb rfl)
          simp [hqb, hdisj.1, hdisj.2]
        · have hqbf : qb = false := Bool.eq_false_iff.mpr hqb
          simp [hqbf]
      · simp [hzx0, hzx1]
  | ask x next ih =>
    by_cases hx0 : x = x0
    · subst hx0
      have hnextT := ih true allowTT false false true qb
        (fun htt => by
          have h := hTT htt
          simp only [evalTree, queriedElems, ↓reduceIte, List.mem_cons, not_or] at h
          exact ⟨fun _ => h.2.2.1, h.2.1, h.2.2.2⟩)
        (fun h => by contradiction)
        (fun h => by contradiction)
      have hnextF := ih false false allowFT allowFF true qb
        (fun h => by contradiction)
        (fun hft => by
          have h := hFT hft
          simp only [evalTree, queriedElems, ↓reduceIte, List.mem_cons, not_or] at h
          exact ⟨fun _ => h.2.2.1, h.2.1, h.2.2.2⟩)
        (fun hff => by
          have h := hFF hff
          simp only [evalTree, queriedElems, ↓reduceIte, List.mem_cons, not_or] at h
          exact ⟨fun _ => h.2.2.1, h.2.1, h.2.2.2⟩)
      have hpTT : pairOnlyHit x x1 fb true true (.ask x next) = pairOnlyHit x x1 fb true true (next true) := by
        simp [pairOnlyHit, evalTree]
      have hpFT : pairOnlyHit x x1 fb false true (.ask x next) = pairOnlyHit x x1 fb false true (next false) := by
        simp [pairOnlyHit, evalTree]
      have hpFF : pairOnlyHit x x1 fb false false (.ask x next) = pairOnlyHit x x1 fb false false (next false) := by
        simp [pairOnlyHit, evalTree]
      rw [hpTT, hpFT, hpFF]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hnextT hnextF
      cases hqb : qb <;> cases hqa : qa <;> simp only [hqb, ↓reduceIte, Bool.false_eq_true] at hnextT hnextF ⊢ <;> omega
    · by_cases hx1 : x = x1
      · subst hx1
        have hnextT := ih true allowTT allowFT false qa true
          (fun htt => by
            have h := hTT htt
            simp only [evalTree, queriedElems, hx0, ↓reduceIte, List.mem_cons, not_or] at h
            exact ⟨h.1, fun _ => h.2.2.1, h.2.2.2⟩)
          (fun hft => by
            have h := hFT hft
            simp only [evalTree, queriedElems, hx0, ↓reduceIte, List.mem_cons, not_or] at h
            exact ⟨h.1, fun _ => h.2.2.1, h.2.2.2⟩)
          (fun h => by contradiction)
        have hnextF := ih false false false allowFF qa true
          (fun h => by contradiction)
          (fun h => by contradiction)
          (fun hff => by
            have h := hFF hff
            simp only [evalTree, queriedElems, hx0, ↓reduceIte, List.mem_cons, not_or] at h
            exact ⟨h.1, fun _ => h.2.2.1, h.2.2.2⟩)
        have hpTT : pairOnlyHit x0 x fb true true (.ask x next) = pairOnlyHit x0 x fb true true (next true) := by
          simp [pairOnlyHit, evalTree, hx0]
        have hpFT : pairOnlyHit x0 x fb false true (.ask x next) = pairOnlyHit x0 x fb false true (next true) := by
          simp [pairOnlyHit, evalTree, hx0]
        have hpFF : pairOnlyHit x0 x fb false false (.ask x next) = pairOnlyHit x0 x fb false false (next false) := by
          simp [pairOnlyHit, evalTree, hx0]
        rw [hpTT, hpFT, hpFF]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hnextT hnextF
        cases hqb : qb <;> cases hqa : qa <;> simp only [hqa, ↓reduceIte, Bool.false_eq_true] at hnextT hnextF ⊢ <;> omega
      · have hnext := ih (fb x) allowTT allowFT allowFF qa qb
          (fun htt => by
            have h := hTT htt
            simp only [evalTree, queriedElems, hx0, hx1, ↓reduceIte, List.mem_cons, not_or] at h
            exact ⟨h.1, h.2.1, h.2.2.2⟩)
          (fun hft => by
            have h := hFT hft
            simp only [evalTree, queriedElems, hx0, hx1, ↓reduceIte, List.mem_cons, not_or] at h
            exact ⟨h.1, h.2.1, h.2.2.2⟩)
          (fun hff => by
            have h := hFF hff
            simp only [evalTree, queriedElems, hx0, hx1, ↓reduceIte, List.mem_cons, not_or] at h
            exact ⟨h.1, h.2.1, h.2.2.2⟩)
        have hpTT : pairOnlyHit x0 x1 fb true true (.ask x next) = pairOnlyHit x0 x1 fb true true (next (fb x)) := by
          simp [pairOnlyHit, evalTree, hx0, hx1]
        have hpFT : pairOnlyHit x0 x1 fb false true (.ask x next) = pairOnlyHit x0 x1 fb false true (next (fb x)) := by
          simp [pairOnlyHit, evalTree, hx0, hx1]
        have hpFF : pairOnlyHit x0 x1 fb false false (.ask x next) = pairOnlyHit x0 x1 fb false false (next (fb x)) := by
          simp [pairOnlyHit, evalTree, hx0, hx1]
        rw [hpTT, hpFT, hpFF]
        exact hnext

theorem bpair_ab_resilient {U State : Type} [DecidableEq U] (base : BloomFilter U State)
    (pairOf : List U → U × U) (S : List U) (n a d : Nat)
    (hS : S.length = n) (had : a ≤ d) (hd : 0 < d) (hpair : ValidPairOf pairOf n)
    (abBound : Int)
    (hbase_ab : ∀ t' : QueryTree U U, ValidABTree S t' →
      sumRange base.nCoins (fun cb => if abWin base S t' cb then 1 else 0) ≤ abBound)
    (t : QueryTree U U) (ht : ValidABTree S t) :
    sumRange (bpairBF base pairOf a d hd).nCoins
      (fun c => if abWin (bpairBF base pairOf a d hd) S t c then 1 else 0) ≤
    ((a * d : Nat) : Int) * (base.nCoins : Int) + ((d * d : Nat) : Int) * abBound := by
  have hp := hpair S hS
  let x0 := (pairOf S).1
  let x1 := (pairOf S).2
  have hx01 : x0 ≠ x1 := hp.2.2
  change sumRange ((d * d) * base.nCoins) (fun c =>
      if abWin (bpairBF base pairOf a d hd) S t c then (1 : Int) else 0) ≤ _
  rw [sumRange_prod (d * d) base.nCoins base.nCoins_pos]
  rw [sumRange_swap]
  have haa_ad : a * a ≤ a * d := Nat.mul_le_mul_left a had
  have had_dd : a * d ≤ d * d := Nat.mul_le_mul_right d had
  have haa_dd : a * a ≤ d * d := Nat.le_trans haa_ad had_dd
  let tTT := substPair x0 x1 true true t
  let tFT := substPair x0 x1 false true t
  let tFF := substPair x0 x1 false false t
  have hcb_split : ∀ cb, cb < base.nCoins →
      sumRange (d * d) (fun i =>
        if abWin (bpairBF base pairOf a d hd) S t (i * base.nCoins + cb) then (1 : Int) else 0) ≤
      ((a * d : Nat) : Int) +
      ((a * a : Nat) : Int) * (if abWin base S tTT cb then (1 : Int) else 0) +
      ((a * d - a * a : Nat) : Int) * (if abWin base S tFT cb then (1 : Int) else 0) +
      ((d * d - a * d : Nat) : Int) * (if abWin base S tFF cb then (1 : Int) else 0) := by
    intro cb hcb
    let fb := base.query (base.setup S cb)
    have hquery_eq : ∀ i x,
        (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + cb)) x =
        if x = x0 then decide (i < a * a) else if x = x1 then decide (i < a * d) else fb x := by
      intro i x
      have hdm := div_mod_prod_id i cb base.nCoins hcb
      simp [bpairBF, hdm.1, hdm.2, x0, x1, fb]
    have hi_bound : ∀ i b0 b1,
        (∀ x, (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + cb)) x =
          if x = x0 then b0 else if x = x1 then b1 else fb x) →
        (if abWin (bpairBF base pairOf a d hd) S t (i * base.nCoins + cb) then (1 : Int) else 0) ≤
        ((pairOnlyHit x0 x1 fb b0 b1 t : Nat) : Int) +
        (if abWin base S (substPair x0 x1 b0 b1 t) cb then (1 : Int) else 0) := by
      intro i b0 b1 hq
      let f' : U → Bool := fun x => if x = x0 then b0 else if x = x1 then b1 else fb x
      have hcongr_eval : ∀ (t0 : QueryTree U U) (f1 f2 : U → Bool),
          (∀ x, f1 x = f2 x) → evalTree f1 t0 = evalTree f2 t0 := by
        intro t0 f1 f2 hfeq
        induction t0 with
        | done z => rfl
        | ask x next ih => simp only [evalTree, hfeq x]; exact ih (f2 x)
      let f1 := (bpairBF base pairOf a d hd).query ((bpairBF base pairOf a d hd).setup S (i * base.nCoins + cb))
      have hev := hcongr_eval t f1 f' hq
      have hsq := substPair_eval_queried x0 x1 b0 b1 fb t
      by_cases hw : abWin (bpairBF base pairOf a d hd) S t (i * base.nCoins + cb) = true
      · have hw' : f' (evalTree f' t) = true := by
          simp only [abWin] at hw
          change f1 (evalTree f1 t) = true at hw
          dsimp only [f1] at hw
          rw [hq (evalTree f1 t), hev] at hw
          exact hw
        by_cases hzx0 : evalTree f' t = x0
        · have hb0 : b0 = true := by simpa [f', hzx0] using hw'
          have hpoh : pairOnlyHit x0 x1 fb b0 b1 t = 1 := by
            change (if (evalTree f' t = x0 ∧ b0 = true) ∨ (evalTree f' t = x1 ∧ b1 = true) then 1 else 0) = 1
            simp [hzx0, hb0]
          simp [hw, hpoh]; omega
        · by_cases hzx1 : evalTree f' t = x1
          · have hb1 : b1 = true := by simpa [f', hzx1, hx01.symm] using hw'
            have hpoh : pairOnlyHit x0 x1 fb b0 b1 t = 1 := by
              change (if (evalTree f' t = x0 ∧ b0 = true) ∨ (evalTree f' t = x1 ∧ b1 = true) then 1 else 0) = 1
              simp [hzx1, hb1]
            simp [hw, hpoh]; omega
          · have hbw : abWin base S (substPair x0 x1 b0 b1 t) cb = true := by
              simp only [abWin]
              change fb (evalTree fb (substPair x0 x1 b0 b1 t)) = true
              rw [hsq.1]
              simpa [f', hzx0, hzx1] using hw'
            simp [hw, hbw]; omega
      · have hwf : abWin (bpairBF base pairOf a d hd) S t (i * base.nCoins + cb) = false :=
          Bool.eq_false_iff.mpr hw
        simp only [hwf, Bool.false_eq_true, ↓reduceIte]
        omega
    have hsplit1 : sumRange (d * d) (fun i =>
        if abWin (bpairBF base pairOf a d hd) S t (i * base.nCoins + cb) then (1 : Int) else 0) =
        sumRange (a * a) (fun i =>
          if abWin (bpairBF base pairOf a d hd) S t (i * base.nCoins + cb) then (1 : Int) else 0) +
        sumRange (a * d - a * a) (fun i =>
          if abWin (bpairBF base pairOf a d hd) S t ((a * a + i) * base.nCoins + cb) then (1 : Int) else 0) +
        sumRange (d * d - a * d) (fun i =>
          if abWin (bpairBF base pairOf a d hd) S t ((a * d + i) * base.nCoins + cb) then (1 : Int) else 0) := by
      have hd1 : a * d + (d * d - a * d) = d * d := Nat.add_sub_cancel' had_dd
      have hd2 : a * a + (a * d - a * a) = a * d := Nat.add_sub_cancel' haa_ad
      have s1 := sumRange_add_split (a * d) (d * d - a * d) (fun i =>
        if abWin (bpairBF base pairOf a d hd) S t (i * base.nCoins + cb) then (1 : Int) else 0)
      have s2 := sumRange_add_split (a * a) (a * d - a * a) (fun i =>
        if abWin (bpairBF base pairOf a d hd) S t (i * base.nCoins + cb) then (1 : Int) else 0)
      rw [hd1] at s1
      rw [hd2] at s2
      rw [s1, s2]
    have h_sTT : sumRange (a * a) (fun i =>
        if abWin (bpairBF base pairOf a d hd) S t (i * base.nCoins + cb) then (1 : Int) else 0) ≤
        ((a * a : Nat) : Int) * (((pairOnlyHit x0 x1 fb true true t : Nat) : Int) +
          (if abWin base S tTT cb then (1 : Int) else 0)) := by
      have hle := sumRange_le (a * a) _ (fun _ => ((pairOnlyHit x0 x1 fb true true t : Nat) : Int) +
          (if abWin base S tTT cb then (1 : Int) else 0)) (fun i hi => hi_bound i true true (fun x => by
            rw [hquery_eq i x]
            have hid : i < a * d := Nat.lt_of_lt_of_le hi haa_ad
            simp [hi, hid]))
      rw [sumRange_const] at hle
      exact hle
    have h_sFT : sumRange (a * d - a * a) (fun i =>
        if abWin (bpairBF base pairOf a d hd) S t ((a * a + i) * base.nCoins + cb) then (1 : Int) else 0) ≤
        ((a * d - a * a : Nat) : Int) * (((pairOnlyHit x0 x1 fb false true t : Nat) : Int) +
          (if abWin base S tFT cb then (1 : Int) else 0)) := by
      have hle := sumRange_le (a * d - a * a) _ (fun _ => ((pairOnlyHit x0 x1 fb false true t : Nat) : Int) +
          (if abWin base S tFT cb then (1 : Int) else 0)) (fun i hi => hi_bound (a * a + i) false true (fun x => by
            rw [hquery_eq (a * a + i) x]
            have h1 : ¬ (a * a + i < a * a) := by omega
            have h2 : a * a + i < a * d := by omega
            simp [h1, h2]))
      rw [sumRange_const] at hle
      exact hle
    have h_sFF : sumRange (d * d - a * d) (fun i =>
        if abWin (bpairBF base pairOf a d hd) S t ((a * d + i) * base.nCoins + cb) then (1 : Int) else 0) ≤
        ((d * d - a * d : Nat) : Int) * (((pairOnlyHit x0 x1 fb false false t : Nat) : Int) +
          (if abWin base S tFF cb then (1 : Int) else 0)) := by
      have hle := sumRange_le (d * d - a * d) _ (fun _ => ((pairOnlyHit x0 x1 fb false false t : Nat) : Int) +
          (if abWin base S tFF cb then (1 : Int) else 0)) (fun i hi => hi_bound (a * d + i) false false (fun x => by
            rw [hquery_eq (a * d + i) x]
            have h1 : ¬ (a * d + i < a * a) := by omega
            have h2 : ¬ (a * d + i < a * d) := by omega
            simp [h1, h2]))
      rw [sumRange_const] at hle
      exact hle
    have hpoh_all := pairOnlyHits_bound x0 x1 hx01 fb a d t true true true false false
      (fun _ => ⟨fun h => by contradiction, fun h => by contradiction, (ht _).2⟩)
      (fun _ => ⟨fun h => by contradiction, fun h => by contradiction, (ht _).2⟩)
      (fun _ => ⟨fun h => by contradiction, fun h => by contradiction, (ht _).2⟩)
    simp only [↓reduceIte, Bool.false_eq_true] at hpoh_all
    have hpoh_bound : a * a * pairOnlyHit x0 x1 fb true true t +
        (a * d - a * a) * pairOnlyHit x0 x1 fb false true t +
        (d * d - a * d) * pairOnlyHit x0 x1 fb false false t ≤ a * d := by
      omega
    have hpoh_int : ((a * a : Nat) : Int) * (pairOnlyHit x0 x1 fb true true t : Int) +
        ((a * d - a * a : Nat) : Int) * (pairOnlyHit x0 x1 fb false true t : Int) +
        ((d * d - a * d : Nat) : Int) * (pairOnlyHit x0 x1 fb false false t : Int) ≤ ((a * d : Nat) : Int) := by
      have h := Int.ofNat_le.mpr hpoh_bound
      simpa [Int.natCast_add, Int.natCast_mul] using h
    rw [hsplit1]
    have hsum_add := Int.add_le_add (Int.add_le_add h_sTT h_sFT) h_sFF
    rw [Int.mul_add, Int.mul_add, Int.mul_add] at hsum_add
    omega
  have houter := sumRange_le base.nCoins _ (fun cb =>
      ((a * d : Nat) : Int) +
      ((a * a : Nat) : Int) * (if abWin base S tTT cb then (1 : Int) else 0) +
      ((a * d - a * a : Nat) : Int) * (if abWin base S tFT cb then (1 : Int) else 0) +
      ((d * d - a * d : Nat) : Int) * (if abWin base S tFF cb then (1 : Int) else 0)) hcb_split
  have hlin : sumRange base.nCoins (fun cb =>
      ((a * d : Nat) : Int) +
      ((a * a : Nat) : Int) * (if abWin base S tTT cb then (1 : Int) else 0) +
      ((a * d - a * a : Nat) : Int) * (if abWin base S tFT cb then (1 : Int) else 0) +
      ((d * d - a * d : Nat) : Int) * (if abWin base S tFF cb then (1 : Int) else 0)) =
      (base.nCoins : Int) * ((a * d : Nat) : Int) +
      ((a * a : Nat) : Int) * sumRange base.nCoins (fun cb => if abWin base S tTT cb then (1 : Int) else 0) +
      ((a * d - a * a : Nat) : Int) * sumRange base.nCoins (fun cb => if abWin base S tFT cb then (1 : Int) else 0) +
      ((d * d - a * d : Nat) : Int) * sumRange base.nCoins (fun cb => if abWin base S tFF cb then (1 : Int) else 0) := by
    rw [sumRange_add, sumRange_add, sumRange_add, sumRange_const,
      sumRange_mul_left, sumRange_mul_left, sumRange_mul_left]
  have hbTT := Int.mul_le_mul_of_nonneg_left (hbase_ab tTT (substPair_validAB S x0 x1 true true t ht)) (Int.natCast_nonneg (a * a))
  have hbFT := Int.mul_le_mul_of_nonneg_left (hbase_ab tFT (substPair_validAB S x0 x1 false true t ht)) (Int.natCast_nonneg (a * d - a * a))
  have hbFF := Int.mul_le_mul_of_nonneg_left (hbase_ab tFF (substPair_validAB S x0 x1 false false t ht)) (Int.natCast_nonneg (d * d - a * d))
  have hdd_eq : ((a * a : Nat) : Int) * abBound + ((a * d - a * a : Nat) : Int) * abBound +
      ((d * d - a * d : Nat) : Int) * abBound = ((d * d : Nat) : Int) * abBound := by
    rw [← Int.add_mul, ← Int.add_mul]
    have hnat : a * a + (a * d - a * a) + (d * d - a * d) = d * d := by omega
    have hi : ((a * a : Nat) : Int) + ((a * d - a * a : Nat) : Int) + ((d * d - a * d : Nat) : Int) = ((d * d : Nat) : Int) := by
      have := congrArg (Nat.cast (R := Int)) hnat
      simpa [Int.natCast_add] using this
    rw [hi]
  have hcomm_ad : (base.nCoins : Int) * ((a * d : Nat) : Int) = ((a * d : Nat) : Int) * (base.nCoins : Int) := Int.mul_comm _ _
  omega

/-! ## Section 7: Theorem 4 — Threshold CPS Resilience Does Not Imply AB-Test Resilience -/

def bitAt (r j : Nat) : Bool := (r / (2 ^ j)) % 2 == 1

def inZ {U : Type} [DecidableEq U] (Z : Nat → Nat → U) (k B : Nat) (x : U) : Bool :=
  (List.range k).any (fun j => (List.range B).any (fun s' => decide (x = Z j s')))

def inT {U : Type} [DecidableEq U] (T : Nat → U) (k : Nat) (x : U) : Bool :=
  (List.range (2 ^ k)).any (fun y => decide (x = T y))

def bleakQueryZ {U : Type} [DecidableEq U] (Z : Nat → Nat → U) (k r s : Nat) (x : U) : Bool :=
  (List.range k).any (fun j => decide (x = Z j s) && bitAt r j)

def bleakBF {U State : Type} [DecidableEq U] (base : BloomFilter U State)
    (zOf : List U → Nat → Nat → U) (tOf : List U → Nat → U)
    (k B : Nat) (hB : 0 < B) :
    BloomFilter U ((Nat → Nat → U) × (Nat → U) × Nat × Nat × State) where
  nCoins := ((2 ^ k) * B) * base.nCoins
  nCoins_pos := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) hB) base.nCoins_pos
  setup S c :=
    let cb := c % base.nCoins
    let q1 := c / base.nCoins
    let r := q1 / B
    let s := q1 % B
    (zOf S, tOf S, r, s, base.setup S cb)
  query st x :=
    let Z := st.1
    let T := st.2.1
    let r := st.2.2.1
    let s := st.2.2.2.1
    let M := st.2.2.2.2
    if inZ Z k B x then bleakQueryZ Z k r s x
    else if inT T k x then decide (x = T r)
    else base.query M x

def ValidLeakLayout {U : Type} (zOf : List U → Nat → Nat → U) (tOf : List U → Nat → U)
    (n k B : Nat) : Prop :=
  ∀ S, S.length = n →
    (∀ j s, j < k → s < B → zOf S j s ∉ S) ∧
    (∀ y, y < 2 ^ k → tOf S y ∉ S) ∧
    (∀ j1 s1 j2 s2, j1 < k → s1 < B → j2 < k → s2 < B → zOf S j1 s1 = zOf S j2 s2 → j1 = j2 ∧ s1 = s2) ∧
    (∀ y1 y2, y1 < 2 ^ k → y2 < 2 ^ k → tOf S y1 = tOf S y2 → y1 = y2) ∧
    (∀ j s y, j < k → s < B → y < 2 ^ k → zOf S j s ≠ tOf S y)

theorem any_range_iff {P : Nat → Bool} {n : Nat} :
    (List.range n).any P = true ↔ ∃ i, i < n ∧ P i = true := by
  simp [List.any_eq_true, List.mem_range]

theorem inZ_false_of_not {U : Type} [DecidableEq U] (Z : Nat → Nat → U) (k B : Nat) (x : U)
    (h : ∀ j s, j < k → s < B → x ≠ Z j s) : inZ Z k B x = false := by
  cases hiz : inZ Z k B x
  · rfl
  · simp only [inZ, any_range_iff] at hiz
    rcases hiz with ⟨j, hj, s, hs, heq⟩
    exact False.elim (h j s hj hs (of_decide_eq_true heq))

theorem inT_false_of_not {U : Type} [DecidableEq U] (T : Nat → U) (k : Nat) (x : U)
    (h : ∀ y, y < 2 ^ k → x ≠ T y) : inT T k x = false := by
  cases hit : inT T k x
  · rfl
  · simp only [inT, any_range_iff] at hit
    rcases hit with ⟨y, hy, heq⟩
    exact False.elim (h y hy (of_decide_eq_true heq))

theorem bleak_completeness {U State : Type} [DecidableEq U] (base : BloomFilter U State)
    (zOf : List U → Nat → Nat → U) (tOf : List U → Nat → U)
    (n k B : Nat) (hB : 0 < B)
    (hlay : ValidLeakLayout zOf tOf n k B)
    (hcomp : BFCompleteness base n) :
    BFCompleteness (bleakBF base zOf tOf k B hB) n := by
  intro S c hS _ x hx
  have hl := hlay S hS
  have hz : inZ (zOf S) k B x = false :=
    inZ_false_of_not (zOf S) k B x (fun j s hj hs heq => hl.1 j s hj hs (heq ▸ hx))
  have ht : inT (tOf S) k x = false :=
    inT_false_of_not (tOf S) k x (fun y hy heq => hl.2.1 y hy (heq ▸ hx))
  have hmod : c % base.nCoins < base.nCoins := Nat.mod_lt c base.nCoins_pos
  have hbase := hcomp S (c % base.nCoins) hS hmod x hx
  simp only [bleakBF, hz, ht, Bool.false_eq_true, ↓reduceIte]
  exact hbase

theorem sumRange_bitAt (k j : Nat) (hj : j < k) :
    sumRange (2 ^ k) (fun r => if bitAt r j then (1 : Int) else 0) = ((2 ^ (k - 1) : Nat) : Int) := by
  induction k generalizing j with
  | zero => omega
  | succ k' ih =>
    have hpow : 2 ^ (k' + 1) = (2 ^ k') * 2 := by rw [Nat.pow_succ]
    rw [hpow, sumRange_prod (2 ^ k') 2 (by decide)]
    cases j with
    | zero =>
      simp only [Nat.add_sub_cancel]
      have hcon : sumRange (2 ^ k') (fun q =>
          sumRange 2 (fun b => if bitAt (q * 2 + b) 0 then (1 : Int) else 0)) =
          sumRange (2 ^ k') (fun _ => (1 : Int)) := by
        apply sumRange_congr
        intro q _
        have hm0 : (q * 2) % 2 = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
        have hm1 : (q * 2 + 1) % 2 = 1 := by omega
        have hb0 : bitAt (q * 2) 0 = false := by simp [bitAt, hm0]
        have hb1 : bitAt (q * 2 + 1) 0 = true := by simp [bitAt, hm1]
        simp [sumRange, hb0, hb1]
      rw [hcon, sumRange_const, Int.mul_one]
    | succ j' =>
      have hj' : j' < k' := by omega
      have hcon : sumRange (2 ^ k') (fun q =>
          sumRange 2 (fun b => if bitAt (q * 2 + b) (j' + 1) then (1 : Int) else 0)) =
          sumRange (2 ^ k') (fun q => 2 * (if bitAt q j' then (1 : Int) else 0)) := by
        apply sumRange_congr
        intro q _
        have hdiv : ∀ b, b < 2 → (q * 2 + b) / 2 ^ (j' + 1) = q / 2 ^ j' := by
          intro b hb
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ j') 2, ← Nat.div_div_eq_div_mul]
          have hq2 : (q * 2 + b) / 2 = q := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
          rw [hq2]
        have h0 : bitAt (q * 2 + 0) (j' + 1) = bitAt q j' := by
          simp only [bitAt, hdiv 0 (by decide)]
        have h1 : bitAt (q * 2 + 1) (j' + 1) = bitAt q j' := by
          simp only [bitAt, hdiv 1 (by decide)]
        change (0 + (if bitAt (q * 2 + 0) (j' + 1) then (1 : Int) else 0)) +
          (if bitAt (q * 2 + 1) (j' + 1) then (1 : Int) else 0) = _
        rw [h0, h1, Int.zero_add]
        omega
      rw [hcon, sumRange_mul_left, ih j' hj']
      have hk_eq : k' + 1 - 1 = (k' - 1) + 1 := by omega
      rw [hk_eq, Nat.pow_succ]
      simp [Int.natCast_mul]
      omega

theorem bleak_soundness {U State : Type} [DecidableEq U] (base : BloomFilter U State)
    (zOf : List U → Nat → Nat → U) (tOf : List U → Nat → U)
    (n k B a d : Nat) (hk : 0 < k) (hB : 0 < B) (_had : a ≤ d)
    (hB_bound : d ≤ 2 * B * a) (hk_bound : d ≤ 2 ^ k * a)
    (hlay : ValidLeakLayout zOf tOf n k B)
    (hsound : BFSoundness base n a d) :
    BFSoundness (bleakBF base zOf tOf k B hB) n a d := by
  intro S x hS hx
  have hl := hlay S hS
  change sumRange (((2 ^ k) * B) * base.nCoins) (fun c =>
      if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S c) x then (1 : Int) else 0) * (d : Int) ≤
      ((((2 ^ k) * B) * base.nCoins : Nat) : Int) * (a : Int)
  rw [sumRange_prod ((2 ^ k) * B) base.nCoins base.nCoins_pos]
  by_cases hxz : inZ (zOf S) k B x = true
  · have hxz' := hxz
    simp only [inZ, any_range_iff] at hxz'
    rcases hxz' with ⟨j0, hj0, s0, hs0, heq0⟩
    have hx_eq : x = zOf S j0 s0 := of_decide_eq_true heq0
    have hcongr : sumRange ((2 ^ k) * B) (fun q1 =>
        sumRange base.nCoins (fun cb =>
          if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S (q1 * base.nCoins + cb)) x then (1 : Int) else 0)) =
        sumRange (2 ^ k) (fun r =>
          sumRange B (fun s =>
            if s = s0 ∧ bitAt r j0 = true then (base.nCoins : Int) else 0)) := by
      rw [sumRange_prod (2 ^ k) B hB]
      apply sumRange_congr
      intro r _
      apply sumRange_congr
      intro s hs
      have hdm1 := div_mod_prod_id r s B hs
      by_cases hcond : s = s0 ∧ bitAt r j0 = true
      · simp only [hcond, and_self, ↓reduceIte]
        have hs_eq : s = s0 := hcond.1
        have hb_eq : bitAt r j0 = true := hcond.2
        have hrow : sumRange base.nCoins (fun cb =>
            if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S ((r * B + s) * base.nCoins + cb)) x then (1 : Int) else 0) =
            sumRange base.nCoins (fun _ => (1 : Int)) := by
          apply sumRange_congr
          intro cb hcb
          have hdm2 := div_mod_prod_id (r * B + s) cb base.nCoins hcb
          have hqz : bleakQueryZ (zOf S) k r s x = true := by
            simp only [bleakQueryZ, any_range_iff]
            exact ⟨j0, hj0, by simp [hx_eq, hs_eq, hb_eq]⟩
          simp [bleakBF, hxz, hdm2.1, hdm1.1, hdm1.2, hqz]
        rw [← hs_eq, hrow, sumRange_const, Int.mul_one]
      · simp only [hcond, ↓reduceIte]
        have hrow : sumRange base.nCoins (fun cb =>
            if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S ((r * B + s) * base.nCoins + cb)) x then (1 : Int) else 0) =
            sumRange base.nCoins (fun _ => (0 : Int)) := by
          apply sumRange_congr
          intro cb hcb
          have hdm2 := div_mod_prod_id (r * B + s) cb base.nCoins hcb
          have hqz : bleakQueryZ (zOf S) k r s x = false := by
            cases hq : bleakQueryZ (zOf S) k r s x
            · rfl
            · simp only [bleakQueryZ, any_range_iff] at hq
              rcases hq with ⟨j, hj, hjb⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hjb
              have heqj := hl.2.2.1 j0 s0 j s hj0 hs0 hj hs (hx_eq.symm.trans hjb.1)
              exact False.elim (hcond ⟨heqj.2.symm, heqj.1 ▸ hjb.2⟩)
          simp [bleakBF, hxz, hdm2.1, hdm1.1, hdm1.2, hqz]
        rw [hrow, sumRange_const, Int.mul_zero]
    rw [hcongr]
    have hinner : sumRange (2 ^ k) (fun r =>
        sumRange B (fun s => if s = s0 ∧ bitAt r j0 = true then (base.nCoins : Int) else 0)) =
        ((2 ^ (k - 1) : Nat) : Int) * (base.nCoins : Int) := by
      have hcon : sumRange (2 ^ k) (fun r =>
          sumRange B (fun s => if s = s0 ∧ bitAt r j0 = true then (base.nCoins : Int) else 0)) =
          sumRange (2 ^ k) (fun r =>
            (if bitAt r j0 then (1 : Int) else 0) * (base.nCoins : Int)) := by
        apply sumRange_congr
        intro r _
        by_cases hbr : bitAt r j0 = true
        · simp only [hbr, ↓reduceIte, Int.one_mul, and_true]
          have hsingle : ∀ m, s0 < m →
              sumRange m (fun s => if s = s0 then (base.nCoins : Int) else 0) = (base.nCoins : Int) := by
            intro m hm
            induction m with
            | zero => omega
            | succ m' ihm =>
              simp only [sumRange]
              by_cases heq : m' = s0
              · subst heq
                have h0 : sumRange m' (fun s => if s = m' then (base.nCoins : Int) else 0) =
                    sumRange m' (fun _ => (0 : Int)) := by
                  apply sumRange_congr
                  intro s hs
                  have hne : s ≠ m' := by omega
                  simp [hne]
                rw [h0, sumRange_const]; simp
              · have hlt : s0 < m' := by omega
                rw [ihm hlt]
                simp [heq]
          exact hsingle B hs0
        · have hbrf : bitAt r j0 = false := by cases hbv : bitAt r j0 <;> simp_all
          simp only [hbrf, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, and_false]
          have h0 : sumRange B (fun _ => (0 : Int)) = 0 := by rw [sumRange_const]; simp
          exact h0
      rw [hcon, sumRange_mul_right, sumRange_bitAt k j0 hj0]
    rw [hinner]
    have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : (k - 1) + 1 = k := by omega
      calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [hk1]
        _ = 2 ^ (k - 1) * 2 := by rw [Nat.pow_succ]
        _ = 2 * 2 ^ (k - 1) := by rw [Nat.mul_comm]
    have hmul_b : (2 ^ (k - 1) * base.nCoins) * d ≤ ((2 ^ k * B) * base.nCoins) * a := by
      have hstep : 2 ^ (k - 1) * d ≤ (2 ^ k * B) * a := by
        rw [hpow2]
        have h1 : 2 ^ (k - 1) * d ≤ 2 ^ (k - 1) * (2 * B * a) := Nat.mul_le_mul_left _ hB_bound
        have h2 : 2 ^ (k - 1) * (2 * B * a) = ((2 * 2 ^ (k - 1)) * B) * a := by ac_rfl
        omega
      calc (2 ^ (k - 1) * base.nCoins) * d
          = base.nCoins * (2 ^ (k - 1) * d) := by ac_rfl
        _ ≤ base.nCoins * ((2 ^ k * B) * a) := Nat.mul_le_mul_left _ hstep
        _ = ((2 ^ k * B) * base.nCoins) * a := by ac_rfl
    have h_int := Int.ofNat_le.mpr hmul_b
    simpa [Int.natCast_mul, Int.mul_assoc] using h_int
  · have hxzf : inZ (zOf S) k B x = false := by cases hbv : inZ (zOf S) k B x <;> simp_all
    by_cases hxt : inT (tOf S) k x = true
    · have hxt' := hxt
      simp only [inT, any_range_iff] at hxt'
      rcases hxt' with ⟨y0, hy0, heq0⟩
      have hx_eq : x = tOf S y0 := of_decide_eq_true heq0
      have hcongr : sumRange ((2 ^ k) * B) (fun q1 =>
          sumRange base.nCoins (fun cb =>
            if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S (q1 * base.nCoins + cb)) x then (1 : Int) else 0)) =
          sumRange (2 ^ k) (fun r =>
            if r = y0 then ((B * base.nCoins : Nat) : Int) else 0) := by
        rw [sumRange_prod (2 ^ k) B hB]
        apply sumRange_congr
        intro r hr
        by_cases hry : r = y0
        · simp only [hry, ↓reduceIte]
          have hB_row : sumRange B (fun s => sumRange base.nCoins (fun cb =>
              if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S ((r * B + s) * base.nCoins + cb)) x then (1 : Int) else 0)) =
              sumRange B (fun _ => (base.nCoins : Int)) := by
            apply sumRange_congr
            intro s hs
            have hdm1 := div_mod_prod_id r s B hs
            have hcb_row : sumRange base.nCoins (fun cb =>
                if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S ((r * B + s) * base.nCoins + cb)) x then (1 : Int) else 0) =
                sumRange base.nCoins (fun _ => (1 : Int)) := by
              apply sumRange_congr
              intro cb hcb
              have hdm2 := div_mod_prod_id (r * B + s) cb base.nCoins hcb
              have hnz : inZ (zOf S) k B x = false := hxzf
              have hnt : inT (tOf S) k x = true := hxt
              simp only [bleakBF, hdm2.1, hdm1.1, hnz, hnt, Bool.false_eq_true, ↓reduceIte]
              rw [hry, hx_eq]
              simp
            rw [hcb_row, sumRange_const, Int.mul_one]
          rw [← hry, hB_row, sumRange_const]
          simp [Int.natCast_mul]
        · simp only [hry, ↓reduceIte]
          have hB_row : sumRange B (fun s => sumRange base.nCoins (fun cb =>
              if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S ((r * B + s) * base.nCoins + cb)) x then (1 : Int) else 0)) =
              sumRange B (fun _ => (0 : Int)) := by
            apply sumRange_congr
            intro s hs
            have hdm1 := div_mod_prod_id r s B hs
            have hcb_row : sumRange base.nCoins (fun cb =>
                if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S ((r * B + s) * base.nCoins + cb)) x then (1 : Int) else 0) =
                sumRange base.nCoins (fun _ => (0 : Int)) := by
              apply sumRange_congr
              intro cb hcb
              have hdm2 := div_mod_prod_id (r * B + s) cb base.nCoins hcb
              have hne : x ≠ tOf S r := by
                intro heq
                have hy_eq := hl.2.2.2.1 y0 r hy0 hr (hx_eq.symm.trans heq)
                exact hry hy_eq.symm
              simp only [bleakBF, hdm2.1, hdm1.1, hxzf, hxt, Bool.false_eq_true, ↓reduceIte,
                decide_eq_false hne]
            rw [hcb_row, sumRange_const, Int.mul_zero]
          rw [hB_row, sumRange_const, Int.mul_zero]
      rw [hcongr]
      have hsingle_r : ∀ m, y0 < m →
          sumRange m (fun r => if r = y0 then ((B * base.nCoins : Nat) : Int) else 0) =
          ((B * base.nCoins : Nat) : Int) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ihm =>
          simp only [sumRange]
          by_cases heq : m' = y0
          · subst heq
            have h0 : sumRange m' (fun r => if r = m' then ((B * base.nCoins : Nat) : Int) else 0) =
                sumRange m' (fun _ => (0 : Int)) := by
              apply sumRange_congr
              intro r _
              have hne : r ≠ m' := by omega
              simp [hne]
            rw [h0, sumRange_const]; simp
          · rw [ihm (by omega)]; simp [heq]
      rw [hsingle_r (2 ^ k) hy0]
      have hmul_t : (B * base.nCoins) * d ≤ ((2 ^ k * B) * base.nCoins) * a := by
        calc (B * base.nCoins) * d
            = (B * base.nCoins) * d := rfl
          _ ≤ (B * base.nCoins) * (2 ^ k * a) := Nat.mul_le_mul_left _ hk_bound
          _ = ((2 ^ k * B) * base.nCoins) * a := by ac_rfl
      have h_int := Int.ofNat_le.mpr hmul_t
      simpa [Int.natCast_mul, Int.mul_assoc] using h_int
    · have hxtf : inT (tOf S) k x = false := by cases hbv : inT (tOf S) k x <;> simp_all
      have hcongr : sumRange ((2 ^ k) * B) (fun q1 =>
          sumRange base.nCoins (fun cb =>
            if (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S (q1 * base.nCoins + cb)) x then (1 : Int) else 0)) =
          sumRange ((2 ^ k) * B) (fun _ =>
            sumRange base.nCoins (fun cb => if base.query (base.setup S cb) x then (1 : Int) else 0)) := by
        apply sumRange_congr
        intro q1 _
        apply sumRange_congr
        intro cb hcb
        have hdm := div_mod_prod_id q1 cb base.nCoins hcb
        simp [bleakBF, hxzf, hxtf, hdm.2]
      rw [hcongr, sumRange_const]
      have hbs := hsound S x hS hx
      have hmul := Int.mul_le_mul_of_nonneg_left hbs (Int.natCast_nonneg ((2 ^ k) * B))
      have hl1 : (((2 ^ k) * B : Nat) : Int) *
          (sumRange base.nCoins (fun cb => if base.query (base.setup S cb) x then (1 : Int) else 0) * (d : Int)) =
          (((2 ^ k) * B : Nat) : Int) *
          sumRange base.nCoins (fun cb => if base.query (base.setup S cb) x then (1 : Int) else 0) * (d : Int) := by
        rw [Int.mul_assoc]
      have hr1 : (((2 ^ k) * B : Nat) : Int) * ((base.nCoins : Int) * (a : Int)) =
          ((((2 ^ k) * B) * base.nCoins : Nat) : Int) * (a : Int) := by
        simp [Int.natCast_mul]; ac_rfl
      exact Int.le_trans (Int.le_of_eq hl1.symm) (Int.le_trans hmul (Int.le_of_eq hr1))

-- Explicit AB-test attack recovering r in at most k * B queries and winning with probability 1
def probeBlockTree {U : Type} (Z : Nat → Nat → U) (j : Nat) :
    Nat → (Bool → QueryTree U U) → QueryTree U U
  | 0, cont => cont false
  | s + 1, cont =>
    .ask (Z j s) (fun b => if b then cont true else probeBlockTree Z j s cont)

def leakAttackTreeAux {U : Type} (Z : Nat → Nat → U) (T : Nat → U) (B : Nat) :
    Nat → Nat → QueryTree U U
  | 0, acc => .done (T acc)
  | j + 1, acc =>
    probeBlockTree Z j B (fun bit =>
      leakAttackTreeAux Z T B j (acc + (if bit then 2 ^ j else 0)))

def leakAttackTree {U : Type} (Z : Nat → Nat → U) (T : Nat → U) (k B : Nat) : QueryTree U U :=
  leakAttackTreeAux Z T B k 0

theorem probeBlock_eval {U : Type} (Z : Nat → Nat → U) (j : Nat) (f : U → Bool)
    (b_ans : Bool) (s_max : Nat) (cont : Bool → QueryTree U U)
    (h1 : b_ans = true → ∃ s0, s0 < s_max ∧ f (Z j s0) = true)
    (h0 : b_ans = false → ∀ s, s < s_max → f (Z j s) = false) :
    evalTree f (probeBlockTree Z j s_max cont) = evalTree f (cont b_ans) := by
  induction s_max with
  | zero =>
    cases b_ans
    · rfl
    · rcases h1 rfl with ⟨s0, hs0, _⟩
      omega
  | succ m ih =>
    simp only [probeBlockTree, evalTree]
    by_cases hfm : f (Z j m) = true
    · have hb : b_ans = true := by
        cases b_ans with
        | true => rfl
        | false =>
          have := h0 rfl m (Nat.lt_succ_self m)
          simp [hfm] at this
      subst hb
      simp [hfm]
    · have hfmf : f (Z j m) = false := by cases hv : f (Z j m) <;> simp_all
      simp only [hfmf, Bool.false_eq_true, ↓reduceIte]
      apply ih
      · intro hb
        rcases h1 hb with ⟨s0, hs0, hfs0⟩
        have hne : s0 ≠ m := fun heq => by subst heq; simp [hfs0] at hfmf
        exact ⟨s0, by omega, hfs0⟩
      · intro hb s hs
        exact h0 hb s (Nat.lt_succ_of_lt hs)

theorem probeBlock_queried_sub {U : Type} (Z : Nat → Nat → U) (j s_max : Nat)
    (cont : Bool → QueryTree U U) (f : U → Bool) :
    ∀ z, z ∈ queriedElems f (probeBlockTree Z j s_max cont) →
      (∃ s, s < s_max ∧ z = Z j s) ∨ (∃ b : Bool, z ∈ queriedElems f (cont b)) := by
  induction s_max with
  | zero =>
    intro z hz
    exact Or.inr ⟨false, hz⟩
  | succ m ih =>
    intro z hz
    simp only [probeBlockTree, queriedElems, List.mem_cons] at hz
    by_cases hfm : f (Z j m) = true
    · simp only [hfm, ↓reduceIte] at hz
      rcases hz with rfl | hz
      · exact Or.inl ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact Or.inr ⟨true, hz⟩
    · have hfmf : f (Z j m) = false := by cases hv : f (Z j m) <;> simp_all
      simp only [hfmf, Bool.false_eq_true, ↓reduceIte] at hz
      rcases hz with rfl | hz
      · exact Or.inl ⟨m, Nat.lt_succ_self m, rfl⟩
      · rcases ih z hz with ⟨s, hs, rfl⟩ | ⟨b, hb⟩
        · exact Or.inl ⟨s, Nat.lt_succ_of_lt hs, rfl⟩
        · exact Or.inr ⟨b, hb⟩

theorem sum_bitAt_eq (m r : Nat) :
    sumRange m (fun j => if bitAt r j then ((2 ^ j : Nat) : Int) else 0) = ((r % 2 ^ m : Nat) : Int) := by
  induction m with
  | zero =>
    simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hdiv_mod : r % (2 ^ k * 2) = r % 2 ^ k + ((r / 2 ^ k) % 2) * 2 ^ k := by
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hlt : r % 2 ^ k < 2 ^ k := Nat.mod_lt r hpos
      have hlt2 : (r / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hdecomp : r = (r / 2 ^ k / 2) * (2 ^ k * 2) + (r % 2 ^ k + (r / 2 ^ k) % 2 * 2 ^ k) := by
        calc r = 2 ^ k * (r / 2 ^ k) + r % 2 ^ k := (Nat.div_add_mod r (2 ^ k)).symm
          _ = 2 ^ k * (2 * (r / 2 ^ k / 2) + (r / 2 ^ k) % 2) + r % 2 ^ k := by rw [Nat.div_add_mod (r / 2 ^ k) 2]
          _ = (r / 2 ^ k / 2) * (2 ^ k * 2) + (r % 2 ^ k + (r / 2 ^ k) % 2 * 2 ^ k) := by
            rw [Nat.mul_add]; ac_rfl
      have hsmall : r % 2 ^ k + (r / 2 ^ k) % 2 * 2 ^ k < 2 ^ k * 2 := by
        have : (r / 2 ^ k) % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        omega
      have h1 : r % (2 ^ k * 2) =
          ((r / 2 ^ k / 2) * (2 ^ k * 2) + (r % 2 ^ k + (r / 2 ^ k) % 2 * 2 ^ k)) % (2 ^ k * 2) :=
        congrArg (· % (2 ^ k * 2)) hdecomp
      rw [h1, Nat.add_comm, Nat.mul_comm (r / 2 ^ k / 2) (2 ^ k * 2), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
    rw [hpow, hdiv_mod]
    by_cases hbit : (r / 2 ^ k) % 2 = 1
    · have hbt : bitAt r k = true := by simp [bitAt, hbit]
      simp [hbt, hbit, Int.natCast_add, Nat.one_mul]
    · have h0 : (r / 2 ^ k) % 2 = 0 := by have := Nat.mod_lt (r / 2 ^ k) (by decide : 0 < 2); omega
      have hbf : bitAt r k = false := by simp [bitAt, h0]
      simp [hbf, h0]

theorem leakAttackTree_valid {U : Type} (S : List U) (zOf : List U → Nat → Nat → U)
    (tOf : List U → Nat → U) (n k B : Nat) (hS : S.length = n)
    (hlay : ValidLeakLayout zOf tOf n k B) :
    ValidABTree S (leakAttackTree (zOf S) (tOf S) k B) := by
  have hl := hlay S hS
  have haux : ∀ m acc f,
      let xStar := evalTree f (leakAttackTreeAux (zOf S) (tOf S) B m acc)
      (∃ y, y < 2 ^ m ∧ xStar = tOf S (acc + y)) ∧
      (∀ z, z ∈ queriedElems f (leakAttackTreeAux (zOf S) (tOf S) B m acc) →
        ∃ j s, j < m ∧ s < B ∧ z = zOf S j s) := by
    intro m
    induction m with
    | zero =>
      intro acc f
      simp only [leakAttackTreeAux, evalTree, queriedElems, Nat.pow_zero]
      exact ⟨⟨0, by decide, by simp⟩, fun z hz => by simp at hz⟩
    | succ m' ih =>
      intro acc f
      simp only [leakAttackTreeAux]
      have hsub := probeBlock_queried_sub (zOf S) m' B
        (fun bit => leakAttackTreeAux (zOf S) (tOf S) B m' (acc + if bit then 2 ^ m' else 0)) f
      have heval_step : ∃ bit : Bool,
          evalTree f (probeBlockTree (zOf S) m' B (fun bit =>
            leakAttackTreeAux (zOf S) (tOf S) B m' (acc + if bit then 2 ^ m' else 0))) =
          evalTree f (leakAttackTreeAux (zOf S) (tOf S) B m' (acc + if bit then 2 ^ m' else 0)) := by
        by_cases hex : ∃ s0, s0 < B ∧ f (zOf S m' s0) = true
        · refine ⟨true, probeBlock_eval (zOf S) m' f true B _ (fun _ => hex) (fun h => by contradiction)⟩
        · refine ⟨false, probeBlock_eval (zOf S) m' f false B _ (fun h => by contradiction) (fun _ s hs => ?_)⟩
          cases hfv : f (zOf S m' s)
          · rfl
          · exact False.elim (hex ⟨s, hs, hfv⟩)
      rcases heval_step with ⟨bit, heval_eq⟩
      rcases ih (acc + if bit then 2 ^ m' else 0) f with ⟨⟨y, hy, hy_eq⟩, _⟩
      constructor
      · refine ⟨(if bit then 2 ^ m' else 0) + y, ?_, ?_⟩
        · rw [Nat.pow_succ]
          cases bit <;> simp <;> omega
        · rw [heval_eq, hy_eq, Nat.add_assoc]
      · intro z hz
        rcases hsub z hz with ⟨s, hs, rfl⟩ | ⟨b, hcont⟩
        · exact ⟨m', s, Nat.lt_succ_self m', hs, rfl⟩
        · rcases (ih (acc + if b then 2 ^ m' else 0) f).2 z hcont with ⟨j, s, hj, hs, rfl⟩
          exact ⟨j, s, Nat.lt_succ_of_lt hj, hs, rfl⟩
  intro f
  rcases haux k 0 f with ⟨⟨y, hy, hy_eq⟩, hq⟩
  simp only [leakAttackTree] at hy_eq hq ⊢
  rw [hy_eq, Nat.zero_add]
  refine ⟨hl.2.1 y hy, ?_⟩
  intro hmem
  rcases hq (tOf S y) hmem with ⟨j, s, hj, hs, heq⟩
  exact hl.2.2.2.2 j s y hj hs hy heq.symm

theorem leakAttackTree_eval {U : Type} [DecidableEq U] (S : List U)
    (zOf : List U → Nat → Nat → U) (tOf : List U → Nat → U)
    (n k B : Nat) (_hB : 0 < B) (_hS : S.length = n)
    (_hlay : ValidLeakLayout zOf tOf n k B)
    (r s : Nat) (hr : r < 2 ^ k) (hs : s < B)
    (f : U → Bool)
    (hfZ : ∀ j s', j < k → s' < B → f (zOf S j s') = (decide (s' = s) && bitAt r j)) :
    evalTree f (leakAttackTree (zOf S) (tOf S) k B) = tOf S r := by
  have haux : ∀ m acc, m ≤ k →
      evalTree f (leakAttackTreeAux (zOf S) (tOf S) B m acc) =
      tOf S (acc + (r % 2 ^ m)) := by
    intro m
    induction m with
    | zero =>
      intro acc _
      simp [leakAttackTreeAux, evalTree, Nat.mod_one]
    | succ m' ih =>
      intro acc hm
      simp only [leakAttackTreeAux]
      have hm' : m' < k := by omega
      have hstep : evalTree f (probeBlockTree (zOf S) m' B (fun bit =>
          leakAttackTreeAux (zOf S) (tOf S) B m' (acc + if bit then 2 ^ m' else 0))) =
          evalTree f (leakAttackTreeAux (zOf S) (tOf S) B m' (acc + if bitAt r m' then 2 ^ m' else 0)) := by
        apply probeBlock_eval
        · intro hbit
          refine ⟨s, hs, ?_⟩
          rw [hfZ m' s hm' hs]
          simp [hbit]
        · intro hbit s' hs'
          rw [hfZ m' s' hm' hs']
          simp [hbit]
      rw [hstep, ih (acc + if bitAt r m' then 2 ^ m' else 0) (by omega)]
      have hsum : (if bitAt r m' then 2 ^ m' else 0) + r % 2 ^ m' = r % 2 ^ (m' + 1) := by
        have hs1 := sum_bitAt_eq (m' + 1) r
        have hs0 := sum_bitAt_eq m' r
        simp only [sumRange] at hs1
        rw [hs0] at hs1
        have h_int : (((if bitAt r m' then 2 ^ m' else 0) + r % 2 ^ m' : Nat) : Int) =
            ((r % 2 ^ (m' + 1) : Nat) : Int) := by
          by_cases hbt : bitAt r m' = true
          · simp [hbt] at hs1 ⊢; omega
          · have hbf : bitAt r m' = false := by cases hbv : bitAt r m' <;> simp_all
            simp [hbf] at hs1 ⊢; omega
        exact Int.ofNat.inj h_int
      rw [Nat.add_assoc, hsum]
  simpa [leakAttackTree, Nat.zero_add, Nat.mod_eq_of_lt hr] using haux k 0 (Nat.le_refl k)

theorem bleak_ab_break {U State : Type} [DecidableEq U] (base : BloomFilter U State)
    (zOf : List U → Nat → Nat → U) (tOf : List U → Nat → U)
    (S : List U) (n k B : Nat) (hB : 0 < B) (hS : S.length = n)
    (hlay : ValidLeakLayout zOf tOf n k B) :
    sumRange (bleakBF base zOf tOf k B hB).nCoins
      (fun c => if abWin (bleakBF base zOf tOf k B hB) S (leakAttackTree (zOf S) (tOf S) k B) c then 1 else 0) =
    ((bleakBF base zOf tOf k B hB).nCoins : Int) := by
  have hl := hlay S hS
  have hcon : sumRange (bleakBF base zOf tOf k B hB).nCoins
      (fun c => if abWin (bleakBF base zOf tOf k B hB) S (leakAttackTree (zOf S) (tOf S) k B) c then (1 : Int) else 0) =
      sumRange (bleakBF base zOf tOf k B hB).nCoins (fun _ => (1 : Int)) := by
    apply sumRange_congr
    intro c hc
    simp only [bleakBF] at hc
    have hq1_lt : c / base.nCoins < (2 ^ k) * B :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at hc; exact hc)
    have hr_lt : (c / base.nCoins) / B < 2 ^ k :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at hq1_lt; exact hq1_lt)
    have hs_lt : (c / base.nCoins) % B < B := Nat.mod_lt _ hB
    let r := (c / base.nCoins) / B
    let s := (c / base.nCoins) % B
    let f := (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S c)
    have hfZ : ∀ j s', j < k → s' < B → f (zOf S j s') = (decide (s' = s) && bitAt r j) := by
      intro j s' hj hs'
      have hiz : inZ (zOf S) k B (zOf S j s') = true := by
        simp only [inZ, any_range_iff]
        exact ⟨j, hj, s', hs', decide_eq_true rfl⟩
      change (if inZ (zOf S) k B (zOf S j s') then bleakQueryZ (zOf S) k r s (zOf S j s') else _) = _
      rw [hiz]
      simp only [↓reduceIte, bleakQueryZ]
      by_cases hss : s' = s
      · subst hss
        by_cases hbr : bitAt r j = true
        · simp only [hbr, Bool.and_true, decide_true, any_range_iff]
          exact ⟨j, hj, by simp [hbr]⟩
        · have hbrf : bitAt r j = false := by cases hbv : bitAt r j <;> simp_all
          simp only [hbrf, Bool.and_false, decide_true]
          cases hq : (List.range k).any (fun j1 => decide (zOf S j s = zOf S j1 s) && bitAt r j1)
          · rfl
          · simp only [any_range_iff, Bool.and_eq_true, decide_eq_true_eq] at hq
            rcases hq with ⟨j1, hj1, heq, hbr1⟩
            have heqj := (hl.2.2.1 j s j1 s hj hs' hj1 hs' heq).1
            rw [← heqj, hbrf] at hbr1
            simp at hbr1
      · simp only [decide_eq_false hss, Bool.false_and]
        cases hq : (List.range k).any (fun j1 => decide (zOf S j s' = zOf S j1 s) && bitAt r j1)
        · rfl
        · simp only [any_range_iff, Bool.and_eq_true, decide_eq_true_eq] at hq
          rcases hq with ⟨j1, hj1, heq, _⟩
          have heqs := (hl.2.2.1 j s' j1 s hj hs' hj1 hs_lt heq).2
          exact False.elim (hss heqs)
    have heval : evalTree f (leakAttackTree (zOf S) (tOf S) k B) = tOf S r :=
      leakAttackTree_eval S zOf tOf n k B hB hS hlay r s hr_lt hs_lt f hfZ
    have hwin_t : f (tOf S r) = true := by
      have hnz : inZ (zOf S) k B (tOf S r) = false :=
        inZ_false_of_not (zOf S) k B (tOf S r) (fun j s' hj hs' heq => hl.2.2.2.2 j s' r hj hs' hr_lt heq.symm)
      have hnt : inT (tOf S) k (tOf S r) = true := by
        simp only [inT, any_range_iff]
        exact ⟨r, hr_lt, decide_eq_true rfl⟩
      change (if inZ (zOf S) k B (tOf S r) then _ else if inT (tOf S) k (tOf S r) then decide (tOf S r = tOf S r) else _) = true
      rw [hnz, hnt]
      simp
    have hab : abWin (bleakBF base zOf tOf k B hB) S (leakAttackTree (zOf S) (tOf S) k B) c = true := by
      simp only [abWin]
      change f (evalTree f (leakAttackTree (zOf S) (tOf S) k B)) = true
      rw [heval, hwin_t]
    simp [hab]
  rw [hcon, sumRange_const, Int.mul_one]

-- CPS bound for bleakBF: every distinct FP outside base is either one of <= k hits in Z or <= 1 hit in T
def stripZT {U : Type} [DecidableEq U] (S : List U) (Z : Nat → Nat → U) (T : Nat → U)
    (k B r s : Nat) : QueryTree U Unit → QueryTree U Unit
  | .done () => .done ()
  | .ask x next =>
    if x ∈ S then stripZT S Z T k B r s (next true)
    else if inZ Z k B x then stripZT S Z T k B r s (next (bleakQueryZ Z k r s x))
    else if inT T k x then stripZT S Z T k B r s (next (decide (x = T r)))
    else .ask x (fun b => stripZT S Z T k B r s (next b))

-- Direct counting decomposition over `extractNonMemLog`
def filterOutZT {U : Type} [DecidableEq U] (Z : Nat → Nat → U) (T : Nat → U) (k B : Nat) :
    List (U × Bool) → List (U × Bool)
  | [] => []
  | p :: rest =>
    if inZ Z k B p.1 || inT T k p.1 then filterOutZT Z T k B rest
    else p :: filterOutZT Z T k B rest

def countZHits {U : Type} [DecidableEq U] (Z : Nat → Nat → U) (k B : Nat) :
    List (U × Bool) → Nat
  | [] => 0
  | p :: rest => (if inZ Z k B p.1 && p.2 then 1 else 0) + countZHits Z k B rest

def countTHits {U : Type} [DecidableEq U] (T : Nat → U) (k : Nat) :
    List (U × Bool) → Nat
  | [] => 0
  | p :: rest => (if inT T k p.1 && p.2 then 1 else 0) + countTHits T k rest

theorem countTruePairs_split_ZT {U : Type} [DecidableEq U] (Z : Nat → Nat → U) (T : Nat → U) (k B : Nat)
    (log : List (U × Bool)) :
    countTruePairs log ≤ countZHits Z k B log + countTHits T k log + countTruePairs (filterOutZT Z T k B log) := by
  induction log with
  | nil => simp [countTruePairs, countZHits, countTHits, filterOutZT]
  | cons p rest ih =>
    rcases p with ⟨x, b⟩
    simp only [countZHits, countTHits, filterOutZT]
    cases b <;> cases hiz : inZ Z k B x <;> cases hit : inT T k x <;> simp [countTruePairs] <;> omega

theorem extractNonMemLog_nodup {U : Type} [DecidableEq U] (S : List U) (f : U → Bool)
    (cache : List (U × Bool)) (t : QueryTree U Unit) :
    let log := extractNonMemLog S f cache t
    (log.map Prod.fst).Nodup ∧ ∀ p ∈ log, p.1 ∉ cache.map Prod.fst ∧ f p.1 = p.2 := by
  induction t generalizing cache with
  | done u =>
    cases u
    simp [extractNonMemLog]
  | ask x next ih =>
    simp only [extractNonMemLog]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      exact ih true cache
    · simp only [hxS, ↓reduceIte]
      cases hlook : lookupCache x cache with
      | some b => exact ih b cache
      | none =>
        have hxCache : x ∉ cache.map Prod.fst := lookupCache_none_not_mem x cache hlook
        rcases ih (f x) ((x, f x) :: cache) with ⟨hnodup, hmem⟩
        constructor
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hxin => ?_, hnodup⟩
          rcases List.mem_map.mp hxin with ⟨p, hp, hpx⟩
          have hnot := (hmem p hp).1
          apply hnot
          simp [hpx]
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hpr
          · exact ⟨hxCache, rfl⟩
          · rcases hmem p hpr with ⟨hnot, hfp⟩
            exact ⟨fun hc => hnot (by simp [hc]), hfp⟩

theorem nodup_sub_list_le {U : Type} [DecidableEq U] (xs ys : List U)
    (hnodup : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x tl ih =>
    have hnd := List.nodup_cons.mp hnodup
    have hx_ys : x ∈ ys := hsub x (by simp)
    have htl_sub : ∀ z ∈ tl, z ∈ ys.erase x := by
      intro z hz
      have hzx : z ≠ x := fun h => hnd.1 (h ▸ hz)
      exact List.mem_erase_of_ne hzx |>.mpr (hsub z (by simp [hz]))
    have hlen := ih (ys.erase x) hnd.2 htl_sub
    have hpos : 0 < ys.length := by cases ys with | nil => simp at hx_ys | cons _ _ => simp
    have herase : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx_ys
    simp only [List.length_cons]
    omega

theorem countZHits_le_k {U : Type} [DecidableEq U] (Z : Nat → Nat → U)
    (k B r s : Nat) (log : List (U × Bool))
    (hnodup : (log.map Prod.fst).Nodup)
    (hf : ∀ p ∈ log, p.2 = true → inZ Z k B p.1 = true → bleakQueryZ Z k r s p.1 = true) :
    countZHits Z k B log ≤ k := by
  let zList := (log.filter (fun p => inZ Z k B p.1 && p.2)).map Prod.fst
  have hcount : countZHits Z k B log = zList.length := by
    induction log with
    | nil => simp [countZHits, zList]
    | cons p rest ih =>
      rcases p with ⟨x, b⟩
      simp only [countZHits, zList, List.filter_cons]
      by_cases hcond : (inZ Z k B x && b) = true
      · simp only [hcond, ↓reduceIte, List.map_cons, List.length_cons]
        have ih' := ih (List.nodup_cons.mp hnodup).2 (fun q hq => hf q (by simp [hq]))
        simp only at ih'
        omega
      · have hfcond : (inZ Z k B x && b) = false := by cases hv : (inZ Z k B x && b) <;> simp_all
        simp only [hfcond, Bool.false_eq_true, ↓reduceIte]
        have ih' := ih (List.nodup_cons.mp hnodup).2 (fun q hq => hf q (by simp [hq]))
        simp only at ih'
        omega
  have hnodup_z : zList.Nodup := by
    clear hcount hf
    induction log with
    | nil => simp [zList]
    | cons p rest ih =>
      have hnd := List.nodup_cons.mp hnodup
      simp only [zList, List.filter_cons]
      by_cases hc : (inZ Z k B p.1 && p.2) = true
      · simp only [hc, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd.2⟩
        rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
        have hq' := List.mem_filter.mp hq
        apply hnd.1
        exact List.mem_map.mpr ⟨q, hq'.1, hqp⟩
      · simp only [hc]
        exact ih hnd.2
  have hsub : ∀ x ∈ zList, x ∈ (List.range k).map (fun j => Z j s) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hp' := List.mem_filter.mp hp
    simp only [Bool.and_eq_true] at hp'
    have hqz := hf p hp'.1 hp'.2.2 hp'.2.1
    simp only [bleakQueryZ, any_range_iff, Bool.and_eq_true, decide_eq_true_eq] at hqz
    rcases hqz with ⟨j, hj, heq, _⟩
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, heq.symm⟩
  have hlen := nodup_sub_list_le zList ((List.range k).map (fun j => Z j s)) hnodup_z hsub
  simp only [List.length_map, List.length_range] at hlen
  omega

theorem countTHits_le_one {U : Type} [DecidableEq U] (T : Nat → U)
    (k r : Nat) (log : List (U × Bool))
    (hnodup : (log.map Prod.fst).Nodup)
    (hf : ∀ p ∈ log, p.2 = true → inT T k p.1 = true → p.1 = T r) :
    countTHits T k log ≤ 1 := by
  let tList := (log.filter (fun p => inT T k p.1 && p.2)).map Prod.fst
  have hcount : countTHits T k log = tList.length := by
    induction log with
    | nil => simp [countTHits, tList]
    | cons p rest ih =>
      rcases p with ⟨x, b⟩
      simp only [countTHits, tList, List.filter_cons]
      by_cases hcond : (inT T k x && b) = true
      · simp only [hcond, ↓reduceIte, List.map_cons, List.length_cons]
        have ih' := ih (List.nodup_cons.mp hnodup).2 (fun q hq => hf q (by simp [hq]))
        simp only at ih'
        omega
      · have hfcond : (inT T k x && b) = false := by cases hv : (inT T k x && b) <;> simp_all
        simp only [hfcond, Bool.false_eq_true, ↓reduceIte]
        have ih' := ih (List.nodup_cons.mp hnodup).2 (fun q hq => hf q (by simp [hq]))
        simp only at ih'
        omega
  have hnodup_t : tList.Nodup := by
    clear hcount hf
    induction log with
    | nil => simp [tList]
    | cons p rest ih =>
      have hnd := List.nodup_cons.mp hnodup
      simp only [tList, List.filter_cons]
      by_cases hc : (inT T k p.1 && p.2) = true
      · simp only [hc, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd.2⟩
        rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
        have hq' := List.mem_filter.mp hq
        apply hnd.1
        exact List.mem_map.mpr ⟨q, hq'.1, hqp⟩
      · simp only [hc]
        exact ih hnd.2
  have hsub : ∀ x ∈ tList, x ∈ [T r] := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hp' := List.mem_filter.mp hp
    simp only [Bool.and_eq_true] at hp'
    have hqt := hf p hp'.1 hp'.2.2 hp'.2.1
    simp [hqt]
  have hlen := nodup_sub_list_le tList [T r] hnodup_t hsub
  simp only [List.length_singleton] at hlen
  omega

theorem extractNonMemLog_ask {U : Type} [DecidableEq U] (S : List U) (f : U → Bool)
    (cache : List (U × Bool)) (x : U) (next : Bool → QueryTree U Unit) :
    extractNonMemLog S f cache (.ask x next) =
      if x ∈ S then extractNonMemLog S f cache (next true)
      else match lookupCache x cache with
        | some b => extractNonMemLog S f cache (next b)
        | none => (x, f x) :: extractNonMemLog S f ((x, f x) :: cache) (next (f x)) := by
  simp only [extractNonMemLog]

theorem stripZT_ask {U : Type} [DecidableEq U] (S : List U) (Z : Nat → Nat → U) (T : Nat → U)
    (k B r s : Nat) (x : U) (next : Bool → QueryTree U Unit) :
    stripZT S Z T k B r s (.ask x next) =
      if x ∈ S then stripZT S Z T k B r s (next true)
      else if inZ Z k B x then stripZT S Z T k B r s (next (bleakQueryZ Z k r s x))
      else if inT T k x then stripZT S Z T k B r s (next (decide (x = T r)))
      else .ask x (fun b => stripZT S Z T k B r s (next b)) := rfl

theorem filterOutZT_cons {U : Type} [DecidableEq U] (Z : Nat → Nat → U) (T : Nat → U)
    (k B : Nat) (p : U × Bool) (rest : List (U × Bool)) :
    filterOutZT Z T k B (p :: rest) =
      if inZ Z k B p.1 || inT T k p.1 then filterOutZT Z T k B rest
      else p :: filterOutZT Z T k B rest := rfl

theorem filterOutZT_eq_stripZT {U : Type} [DecidableEq U] (S : List U)
    (Z : Nat → Nat → U) (T : Nat → U) (k B r s : Nat)
    (fb : U → Bool)
    (t : QueryTree U Unit) (cache cacheb : List (U × Bool))
    (hcache : ∀ x, inZ Z k B x = false → inT T k x = false → lookupCache x cache = lookupCache x cacheb)
    (hcache_zt : ∀ x b, lookupCache x cache = some b →
      (inZ Z k B x = true → b = bleakQueryZ Z k r s x) ∧
      (inZ Z k B x = false → inT T k x = true → b = decide (x = T r))) :
    let f := fun x =>
      if inZ Z k B x then bleakQueryZ Z k r s x
      else if inT T k x then decide (x = T r)
      else fb x
    filterOutZT Z T k B (extractNonMemLog S f cache t) =
      extractNonMemLog S fb cacheb (stripZT S Z T k B r s t) := by
  induction t generalizing cache cacheb with
  | done u =>
    cases u
    simp [extractNonMemLog, stripZT, filterOutZT]
  | ask x next ih =>
    dsimp only
    rw [extractNonMemLog_ask, stripZT_ask]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      exact ih true cache cacheb hcache hcache_zt
    · simp only [hxS, ↓reduceIte]
      by_cases hiz : inZ Z k B x = true
      · simp only [hiz, ↓reduceIte]
        cases hlook : lookupCache x cache with
        | some b =>
          have hbeq : b = bleakQueryZ Z k r s x := (hcache_zt x b hlook).1 hiz
          subst hbeq
          exact ih (bleakQueryZ Z k r s x) cache cacheb hcache hcache_zt
        | none =>
          rw [filterOutZT_cons]
          simp only [hiz, Bool.true_or, ↓reduceIte]
          have hcache' : ∀ z, inZ Z k B z = false → inT T k z = false →
              lookupCache z ((x, bleakQueryZ Z k r s x) :: cache) = lookupCache z cacheb := by
            intro z hnz hnt
            simp only [lookupCache]
            have hzx : z ≠ x := fun heq => by subst heq; simp [hiz] at hnz
            simp only [hzx, ↓reduceIte]
            exact hcache z hnz hnt
          have hcache_zt' : ∀ z b, lookupCache z ((x, bleakQueryZ Z k r s x) :: cache) = some b →
              (inZ Z k B z = true → b = bleakQueryZ Z k r s z) ∧
              (inZ Z k B z = false → inT T k z = true → b = decide (z = T r)) := by
            intro z b hzb
            simp only [lookupCache] at hzb
            by_cases hzx : z = x
            · subst hzx
              simp only [↓reduceIte, Option.some.injEq] at hzb
              exact ⟨fun _ => hzb.symm, fun hnz => False.elim (by simp [hiz] at hnz)⟩
            · simp only [hzx, ↓reduceIte] at hzb
              exact hcache_zt z b hzb
          exact ih (bleakQueryZ Z k r s x) ((x, bleakQueryZ Z k r s x) :: cache) cacheb hcache' hcache_zt'
      · have hizf : inZ Z k B x = false := Bool.eq_false_iff.mpr hiz
        simp only [hizf, Bool.false_eq_true, ↓reduceIte]
        by_cases hit : inT T k x = true
        · simp only [hit, ↓reduceIte]
          cases hlook : lookupCache x cache with
          | some b =>
            have hbeq : b = decide (x = T r) := (hcache_zt x b hlook).2 hizf hit
            subst hbeq
            exact ih (decide (x = T r)) cache cacheb hcache hcache_zt
          | none =>
            rw [filterOutZT_cons]
            simp only [hizf, hit, Bool.false_or, ↓reduceIte]
            have hcache' : ∀ z, inZ Z k B z = false → inT T k z = false →
                lookupCache z ((x, decide (x = T r)) :: cache) = lookupCache z cacheb := by
              intro z hnz hnt
              simp only [lookupCache]
              have hzx : z ≠ x := fun heq => by subst heq; simp [hit] at hnt
              simp only [hzx, ↓reduceIte]
              exact hcache z hnz hnt
            have hcache_zt' : ∀ z b, lookupCache z ((x, decide (x = T r)) :: cache) = some b →
                (inZ Z k B z = true → b = bleakQueryZ Z k r s z) ∧
                (inZ Z k B z = false → inT T k z = true → b = decide (z = T r)) := by
              intro z b hzb
              simp only [lookupCache] at hzb
              by_cases hzx : z = x
              · subst hzx
                simp only [↓reduceIte, Option.some.injEq] at hzb
                exact ⟨fun hiz' => False.elim (by simp [hiz'] at hizf), fun _ _ => hzb.symm⟩
              · simp only [hzx, ↓reduceIte] at hzb
                exact hcache_zt z b hzb
            exact ih (decide (x = T r)) ((x, decide (x = T r)) :: cache) cacheb hcache' hcache_zt'
        · have hitf : inT T k x = false := Bool.eq_false_iff.mpr hit
          simp only [hitf, Bool.false_eq_true, ↓reduceIte]
          rw [extractNonMemLog_ask]
          simp only [hxS, ↓reduceIte]
          rw [hcache x hizf hitf]
          cases hlookb : lookupCache x cacheb with
          | some b => exact ih b cache cacheb hcache hcache_zt
          | none =>
            rw [filterOutZT_cons]
            simp only [hizf, hitf, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            have hcache' : ∀ z, inZ Z k B z = false → inT T k z = false →
                lookupCache z ((x, fb x) :: cache) = lookupCache z ((x, fb x) :: cacheb) := by
              intro z hnz hnt
              simp only [lookupCache]
              by_cases hzx : z = x
              · simp [hzx]
              · simp only [hzx, ↓reduceIte]
                exact hcache z hnz hnt
            have hcache_zt' : ∀ z b, lookupCache z ((x, fb x) :: cache) = some b →
                (inZ Z k B z = true → b = bleakQueryZ Z k r s z) ∧
                (inZ Z k B z = false → inT T k z = true → b = decide (z = T r)) := by
              intro z b hzb
              simp only [lookupCache] at hzb
              by_cases hzx : z = x
              · subst hzx
                simp only [↓reduceIte, Option.some.injEq] at hzb
                exact ⟨fun hiz' => False.elim (by simp [hiz'] at hizf),
                  fun _ hit' => False.elim (by simp [hit'] at hitf)⟩
              · simp only [hzx, ↓reduceIte] at hzb
                exact hcache_zt z b hzb
            exact congrArg ((x, fb x) :: ·)
              (ih (fb x) ((x, fb x) :: cache) ((x, fb x) :: cacheb) hcache' hcache_zt')

theorem bleak_cps_fp_bound {U State : Type} [DecidableEq U]
    (base : BloomFilter U State) (zOf : List U → Nat → Nat → U) (tOf : List U → Nat → U)
    (S : List U) (n k B : Nat) (hB : 0 < B) (hS : S.length = n)
    (hlay : ValidLeakLayout zOf tOf n k B)
    (t : QueryTree U Unit) (c : Nat) :
    let r := (c / base.nCoins) / B
    let s := (c / base.nCoins) % B
    let cb := c % base.nCoins
    cpsFPs (bleakBF base zOf tOf k B hB) S t c ≤
      k + 1 + cpsFPs base S (stripZT S (zOf S) (tOf S) k B r s t) cb := by
  intro r s cb
  have hl := hlay S hS
  let f := (bleakBF base zOf tOf k B hB).query ((bleakBF base zOf tOf k B hB).setup S c)
  let fb := base.query (base.setup S cb)
  let log := extractNonMemLog S f [] t
  have hnd := extractNonMemLog_nodup S f [] t
  have hsplit := countTruePairs_split_ZT (zOf S) (tOf S) k B log
  have hz_le : countZHits (zOf S) k B log ≤ k := by
    apply countZHits_le_k (zOf S) k B r s log hnd.1
    intro p hp hp2 hiz
    have hfp := (hnd.2 p hp).2
    change (if inZ (zOf S) k B p.1 then bleakQueryZ (zOf S) k r s p.1 else _) = p.2 at hfp
    rw [hiz, hp2] at hfp
    exact hfp
  have ht_le : countTHits (tOf S) k log ≤ 1 := by
    apply countTHits_le_one (tOf S) k r log hnd.1
    intro p hp hp2 hit
    have hfp := (hnd.2 p hp).2
    change (if inZ (zOf S) k B p.1 then bleakQueryZ (zOf S) k r s p.1 else if inT (tOf S) k p.1 then decide (p.1 = tOf S r) else fb p.1) = p.2 at hfp
    have hizf : inZ (zOf S) k B p.1 = false := by
      apply inZ_false_of_not
      intro j s' hj hs' heq
      simp only [inT, any_range_iff, decide_eq_true_eq] at hit
      rcases hit with ⟨y, hy, heqy⟩
      exact hl.2.2.2.2 j s' y hj hs' hy (heq.symm.trans heqy)
    rw [hizf, hit, hp2] at hfp
    simp only [Bool.false_eq_true, ↓reduceIte] at hfp
    exact of_decide_eq_true hfp
  have hfilt := filterOutZT_eq_stripZT S (zOf S) (tOf S) k B r s fb t [] []
    (fun _ _ _ => rfl) (fun _ _ h => by simp [lookupCache] at h)
  have hfilt' : countTruePairs (filterOutZT (zOf S) (tOf S) k B log) =
      countTruePairs (extractNonMemLog S fb [] (stripZT S (zOf S) (tOf S) k B r s t)) :=
    congrArg countTruePairs hfilt
  change countTruePairs log ≤ k + 1 + countTruePairs (extractNonMemLog S fb [] (stripZT S (zOf S) (tOf S) k B r s t))
  rw [← hfilt']
  omega

theorem bleak_cps_win_bound {U State : Type} [DecidableEq U]
    (base : BloomFilter U State) (zOf : List U → Nat → Nat → U) (tOf : List U → Nat → U)
    (S : List U) (n k B tau : Nat) (hB : 0 < B) (hS : S.length = n)
    (hlay : ValidLeakLayout zOf tOf n k B)
    (t : QueryTree U Unit) (bound : Int)
    (hbase_cps : ∀ t' : QueryTree U Unit,
      sumRange base.nCoins (fun cb => if cpsWin base S t' (tau - (k + 1)) cb then 1 else 0) ≤ bound) :
    sumRange (bleakBF base zOf tOf k B hB).nCoins (fun c => if cpsWin (bleakBF base zOf tOf k B hB) S t tau c then 1 else 0) ≤
      (((2 ^ k) * B : Nat) : Int) * bound := by
  change sumRange (((2 ^ k) * B) * base.nCoins) (fun c =>
      if cpsWin (bleakBF base zOf tOf k B hB) S t tau c then (1 : Int) else 0) ≤ _
  rw [sumRange_prod ((2 ^ k) * B) base.nCoins base.nCoins_pos]
  have hrow : ∀ q1, q1 < (2 ^ k) * B →
      sumRange base.nCoins (fun cb =>
        if cpsWin (bleakBF base zOf tOf k B hB) S t tau (q1 * base.nCoins + cb) then (1 : Int) else 0) ≤ bound := by
    intro q1 _
    let r := q1 / B
    let s := q1 % B
    have hle : sumRange base.nCoins (fun cb =>
          if cpsWin (bleakBF base zOf tOf k B hB) S t tau (q1 * base.nCoins + cb) then (1 : Int) else 0) ≤
        sumRange base.nCoins (fun cb =>
          if cpsWin base S (stripZT S (zOf S) (tOf S) k B r s t) (tau - (k + 1)) cb then (1 : Int) else 0) := by
      apply sumRange_le
      intro cb hcb
      have hdm := div_mod_prod_id q1 cb base.nCoins hcb
      have hfp := bleak_cps_fp_bound base zOf tOf S n k B hB hS hlay t (q1 * base.nCoins + cb)
      simp only [hdm.1, hdm.2] at hfp
      change cpsFPs (bleakBF base zOf tOf k B hB) S t (q1 * base.nCoins + cb) ≤
        k + 1 + cpsFPs base S (stripZT S (zOf S) (tOf S) k B r s t) cb at hfp
      by_cases hw : cpsWin (bleakBF base zOf tOf k B hB) S t tau (q1 * base.nCoins + cb) = true
      · have hw_cp := hw
        simp only [cpsWin, decide_eq_true_eq] at hw_cp
        have hw' : tau - (k + 1) ≤ cpsFPs base S (stripZT S (zOf S) (tOf S) k B r s t) cb := by omega
        have hcw : cpsWin base S (stripZT S (zOf S) (tOf S) k B r s t) (tau - (k + 1)) cb = true := by
          simp [cpsWin, hw']
        simp [hw, hcw]
      · have hwf : cpsWin (bleakBF base zOf tOf k B hB) S t tau (q1 * base.nCoins + cb) = false := by
          cases hv : cpsWin (bleakBF base zOf tOf k B hB) S t tau (q1 * base.nCoins + cb) <;> simp_all
        simp only [hwf, Bool.false_eq_true, ↓reduceIte]
        split <;> omega
    exact Int.le_trans hle (hbase_cps (stripZT S (zOf S) (tOf S) k B r s t))
  have hsum := sumRange_le ((2 ^ k) * B) _ (fun _ => bound) hrow
  rw [sumRange_const] at hsum
  exact hsum

/-! ## Section 8: Explicit `Nat` Universe Witnesses for All Layouts -/

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

theorem le_maxList {x : Nat} {L : List Nat} (hx : x ∈ L) : x ≤ maxList L := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [maxList]
    rcases hx with rfl | hy
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hy) (Nat.le_max_right _ _)

def natFreshOracle (bound : Nat) : FreshOracle Nat bound where
  fresh L := maxList L + 1
  fresh_not_mem L _ hmem := by
    have hle := le_maxList hmem
    omega

def natPairOf (S : List Nat) : Nat × Nat :=
  (maxList S + 1, maxList S + 2)

theorem natPairOf_valid (n : Nat) : ValidPairOf natPairOf n := by
  intro S _
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := le_maxList h; simp [natPairOf] at this; omega
  · have := le_maxList h; simp [natPairOf] at this; omega
  · simp [natPairOf]

def natZOf (B : Nat) (S : List Nat) (j s : Nat) : Nat :=
  maxList S + 1 + j * B + s

def natTOf (k B : Nat) (S : List Nat) (y : Nat) : Nat :=
  maxList S + 1 + k * B + y

theorem natLeakLayout_valid (n k B : Nat) :
    ValidLeakLayout (natZOf B) (natTOf k B) n k B := by
  intro S _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j s _ _ hmem
    have := le_maxList hmem
    simp [natZOf] at this
    omega
  · intro y _ hmem
    have := le_maxList hmem
    simp [natTOf] at this
    omega
  · intro j1 s1 j2 s2 _ hs1 _ hs2 heq
    simp only [natZOf] at heq
    have heq' : j1 * B + s1 = j2 * B + s2 := by omega
    have hj : j1 = j2 := by
      have h1 := div_mod_prod_id j1 s1 B hs1
      have h2 := div_mod_prod_id j2 s2 B hs2
      rw [← h1.1, ← h2.1, heq']
    have hs : s1 = s2 := by
      have h1 := div_mod_prod_id j1 s1 B hs1
      have h2 := div_mod_prod_id j2 s2 B hs2
      rw [← h1.2, ← h2.2, heq']
    exact ⟨hj, hs⟩
  · intro y1 y2 _ _ heq
    simp only [natTOf] at heq
    omega
  · intro j s y hj hs _ heq
    simp only [natZOf, natTOf] at heq
    have hlt : j * B + s < k * B := by
      have h1 : j * B + B ≤ k * B := by
        have : (j + 1) * B ≤ k * B := Nat.mul_le_mul_right B hj
        simpa [Nat.add_mul, Nat.one_mul] using this
      omega
    omega

end BloomFilters

