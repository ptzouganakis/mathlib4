import Mathlib

/-!
# A Modular Divisibility Algorithm

Given A, B and m, with B > 0, m > 1 and gcd(B,m) = 1,
the algorithm repeatedly chooses the unique k in {1,...,m}
such that k*B = A modulo m.

The next value is (A-k*B)/m, provided k*B <= A.

The main theorem proves that the algorithm reaches zero
if and only if B divides the initial value.
-/

/-! ## 1. Definition of the next value -/

def nextValue (A B m k : ℕ) : ℕ :=
  (A - k * B) / m

/-! ## 2. Divisibility under subtraction -/

theorem divisible_sub_multiple
    (A B k : ℕ)
    (hdiv : B ∣ A) :
    B ∣ A - k * B := by
  obtain ⟨q, hq⟩ := hdiv
  rw [hq]
  by_cases h : k ≤ q
  · have hEq : B * q - k * B = B * (q - k) := by
      rw [Nat.mul_comm k B, Nat.mul_sub_left_distrib]
    rw [hEq]
    exact ⟨q - k, rfl⟩
  · have hkq : q ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hle : B * q ≤ k * B := by
      calc
        B * q = q * B := Nat.mul_comm B q
        _ ≤ k * B := Nat.mul_le_mul_right B hkq
    have hZero : B * q - k * B = 0 :=
      Nat.sub_eq_zero_of_le hle
    rw [hZero]
    exact Nat.dvd_zero B

theorem divisibility_equivalent
    (A B k : ℕ)
    (hbound : k * B ≤ A) :
    (B ∣ A) ↔ (B ∣ A - k * B) := by
  constructor
  · exact divisible_sub_multiple A B k
  · intro h
    have hEq : A = (A - k * B) + k * B := by
      omega
    rw [hEq]
    apply dvd_add h
    exact ⟨k, Nat.mul_comm k B⟩

/-! ## 3. Preservation of divisibility in one step -/

theorem algorithm_step_preserves_divisibility_forward
    (A B m k : ℕ)
    (hm : 0 < m)
    (hcop : Nat.Coprime B m)
    (hbound : k * B ≤ A)
    (hmod : (A - k * B) % m = 0) :
    B ∣ A → B ∣ nextValue A B m k := by
  intro hA
  have hsub : B ∣ A - k * B :=
    (divisibility_equivalent A B k hbound).mp hA
  have hdiv : m ∣ A - k * B :=
    Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨q, hq⟩ := hdiv
  have hnext : nextValue A B m k = q := by
    unfold nextValue
    rw [hq, Nat.mul_comm m q]
    exact Nat.mul_div_left q hm
  rw [hnext]
  have hmul : B ∣ m * q := by
    rw [hq] at hsub
    exact hsub
  exact (hcop.dvd_mul_left).mp hmul

theorem algorithm_step_preserves_divisibility_backward
    (A B m k : ℕ)
    (hbound : k * B ≤ A)
    (hmod : (A - k * B) % m = 0)
    (hnext : B ∣ nextValue A B m k) :
    B ∣ A := by
  have hEq : A = (A - k * B) + k * B := by
    omega
  have hdivmod : m ∣ A - k * B :=
    Nat.dvd_of_mod_eq_zero hmod
  have hdiv : m * nextValue A B m k = A - k * B := by
    unfold nextValue
    exact Nat.mul_div_cancel' hdivmod
  rw [hEq, ← hdiv]
  apply dvd_add
  · exact dvd_mul_of_dvd_right hnext m
  · exact ⟨k, Nat.mul_comm k B⟩

theorem algorithm_step_preserves_divisibility
    (A B m k : ℕ)
    (hm : 0 < m)
    (hcop : Nat.Coprime B m)
    (hbound : k * B ≤ A)
    (hmod : (A - k * B) % m = 0) :
    (B ∣ A) ↔ (B ∣ nextValue A B m k) := by
  constructor
  · intro hA
    exact algorithm_step_preserves_divisibility_forward
      A B m k hm hcop hbound hmod hA
  · intro hnext
    exact algorithm_step_preserves_divisibility_backward
      A B m k hbound hmod hnext

/-! ## 4. Existence and uniqueness of the modular representative -/

theorem unique_algorithm_representative
    (B m k1 k2 : ℕ)
    (_hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (h1 : 1 ≤ k1)
    (h1m : k1 ≤ m)
    (h2 : 1 ≤ k2)
    (h2m : k2 ≤ m)
    (hmod :
      (k1 : ZMod m) * (B : ZMod m) =
      (k2 : ZMod m) * (B : ZMod m)) :
    k1 = k2 := by

  let u : (ZMod m)ˣ := ZMod.unitOfCoprime B hcop

  have hu : (B : ZMod m) = (u : ZMod m) := by
    exact (ZMod.coe_unitOfCoprime B hcop).symm

  have hcancel : (k1 : ZMod m) = (k2 : ZMod m) := by
    have h := congrArg (fun x : ZMod m => x * ↑(u⁻¹)) hmod
    simpa [hu, mul_assoc] using h

  have hv := congrArg ZMod.val hcancel

  have hrem : k1 % m = k2 % m := by
    simpa only [ZMod.val_natCast] using hv

  by_cases hk1 : k1 = m
  · have hk2 : k2 = m := by
      by_contra hne
      have hlt : k2 < m := by omega
      rw [hk1, Nat.mod_self] at hrem
      rw [Nat.mod_eq_of_lt hlt] at hrem
      omega
    omega
  · have hk1lt : k1 < m := by omega
    by_cases hk2 : k2 = m
    · rw [hk2, Nat.mod_self] at hrem
      rw [Nat.mod_eq_of_lt hk1lt] at hrem
      omega
    · have hk2lt : k2 < m := by omega
      rw [Nat.mod_eq_of_lt hk1lt,
          Nat.mod_eq_of_lt hk2lt] at hrem
      exact hrem

theorem exists_correct_algorithm_representative
    (A B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
      (k : ZMod m) * (B : ZMod m) = (A : ZMod m) := by

  let _ : NeZero m := ⟨by omega⟩

  let u : (ZMod m)ˣ := ZMod.unitOfCoprime B hcop
  let z : ZMod m := (A : ZMod m) * ↑(u⁻¹)

  have hu : (B : ZMod m) = (u : ZMod m) := by
    exact (ZMod.coe_unitOfCoprime B hcop).symm

  have hz : z * (B : ZMod m) = (A : ZMod m) := by
    dsimp [z]
    rw [hu]
    simp only [mul_assoc, Units.inv_mul, mul_one]

  have hzval : (z.val : ZMod m) = z := by
    exact ZMod.natCast_zmod_val z

  let k : ℕ := if z.val = 0 then m else z.val

  have hkval : (k : ZMod m) = z := by
    by_cases hz0 : z.val = 0
    · have hzzero : z = 0 := by
        simpa [hz0] using hzval.symm
      simp [k, hzzero]
    · simp [k, hz0, hzval]

  have hk1 : 1 ≤ k := by
    dsimp [k]
    split
    · omega
    · have : 0 < z.val := Nat.pos_of_ne_zero ‹z.val ≠ 0›
      omega

  have hkm : k ≤ m := by
    dsimp [k]
    split
    · omega
    · exact Nat.le_of_lt (ZMod.val_lt z)

  refine ⟨k, hk1, hkm, ?_⟩
  rw [hkval]
  exact hz

theorem existsUnique_algorithm_representative
    (A B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m) :
    ∃! k : ℕ,
      1 ≤ k ∧
      k ≤ m ∧
      (k : ZMod m) * (B : ZMod m) = (A : ZMod m) := by

  obtain ⟨k, hk1, hkm, hmod⟩ :=
    exists_correct_algorithm_representative A B m hm hcop

  refine ⟨k, ⟨hk1, hkm, hmod⟩, ?_⟩

  intro j hj

  have hkj :
      (k : ZMod m) * (B : ZMod m) =
      (j : ZMod m) * (B : ZMod m) :=
    hmod.trans hj.2.2.symm

  have hEq := unique_algorithm_representative
    B m k j hm hcop
    hk1 hkm hj.1 hj.2.1 hkj

  exact hEq.symm

/-! ## 5. Divisibility of the subtraction -/

theorem representative_subtraction_divisible
    (A B m k : ℕ)
    (hbound : k * B ≤ A)
    (hmod :
      (k : ZMod m) * (B : ZMod m) = (A : ZMod m)) :
    m ∣ A - k * B := by

  have hzero :
      ((A - k * B : ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_sub hbound]
    rw [← hmod]
    simp

  have hval := congrArg ZMod.val hzero

  have hrem : (A - k * B) % m = 0 := by
    simpa only [ZMod.val_natCast, ZMod.val_zero] using hval

  exact Nat.dvd_of_mod_eq_zero hrem

theorem algorithm_step_preserves_divisibility_from_representative
    (A B m k : ℕ)
    (hm : 0 < m)
    (hcop : Nat.Coprime B m)
    (hbound : k * B ≤ A)
    (hmod :
      (k : ZMod m) * (B : ZMod m) = (A : ZMod m)) :
    (B ∣ A) ↔ (B ∣ nextValue A B m k) := by

  apply algorithm_step_preserves_divisibility
    A B m k hm hcop hbound

  exact Nat.mod_eq_zero_of_dvd
    (representative_subtraction_divisible A B m k hbound hmod)

/-! ## 6. Strict decrease -/

theorem algorithm_step_strict_decrease
    (A B m k : ℕ)
    (_hm : 1 < m)
    (hbound : k * B ≤ A)
    (hpositive : 0 < k * B) :
    nextValue A B m k < A := by

  unfold nextValue

  have hsub : A - k * B < A := by
    omega

  have hdiv : (A - k * B) / m ≤ A - k * B := by
    exact Nat.div_le_self _ _

  omega

/-! ## 7. Definition of a permitted step -/

def canPerformStep (A B m : ℕ) : Prop :=
  ∃ k : ℕ,
    1 ≤ k ∧
    k ≤ m ∧
    (k : ZMod m) * (B : ZMod m) = (A : ZMod m) ∧
    k * B ≤ A

theorem permitted_step_decreases
    (A B m : ℕ)
    (hm : 1 < m)
    (hpositive : 0 < B)
    (hstep : canPerformStep A B m) :
    ∃ k : ℕ, nextValue A B m k < A := by

  obtain ⟨k, hk1, hkm, hmod, hbound⟩ := hstep

  have hprod : 0 < k * B :=
    Nat.mul_pos (by omega) hpositive

  exact ⟨k, algorithm_step_strict_decrease
    A B m k hm hbound hprod⟩

/-! ## 8. A step exists whenever B divides a positive A -/

theorem divisible_implies_canPerformStep
    (A B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (_hB : 0 < B)
    (hA : 0 < A)
    (hdiv : B ∣ A) :
    canPerformStep A B m := by

  let _ : NeZero m := ⟨by omega⟩

  obtain ⟨q, hq⟩ := hdiv

  have hqpos : 0 < q := by
    by_contra hn
    have hqzero : q = 0 := Nat.eq_zero_of_not_pos hn
    rw [hq, hqzero] at hA
    simp at hA

  obtain ⟨k, hk1, hkm, hmod⟩ :=
    exists_correct_algorithm_representative A B m hm hcop

  have hqmod :
      (q : ZMod m) * (B : ZMod m) = (A : ZMod m) := by
    calc
      (q : ZMod m) * (B : ZMod m) =
          (B : ZMod m) * (q : ZMod m) := mul_comm _ _
      _ = ((B * q : ℕ) : ZMod m) := by simp
      _ = (A : ZMod m) := by rw [hq]

  let u : (ZMod m)ˣ := ZMod.unitOfCoprime B hcop

  have hu : (B : ZMod m) = (u : ZMod m) := by
    exact (ZMod.coe_unitOfCoprime B hcop).symm

  have hcancel :
      (k : ZMod m) = (q : ZMod m) := by
    have h := congrArg
      (fun x : ZMod m => x * ↑(u⁻¹))
      (hmod.trans hqmod.symm)
    simpa [hu, mul_assoc] using h

  have hv := congrArg ZMod.val hcancel

  have hrem : k % m = q % m := by
    simpa only [ZMod.val_natCast] using hv

  have hkq : k ≤ q := by
    by_cases hk : k = m

    · have hqrem : q % m = 0 := by
        rw [hk, Nat.mod_self] at hrem
        exact hrem.symm

      have hdecomp : q % m + m * (q / m) = q :=
        Nat.mod_add_div q m

      have hqeq : m * (q / m) = q := by
        simpa [hqrem] using hdecomp

      have hquot : 0 < q / m := by
        by_contra hn
        have hz : q / m = 0 := Nat.eq_zero_of_not_pos hn
        rw [hz] at hqeq
        simp at hqeq
        exact (Nat.ne_of_gt hqpos) hqeq.symm

      have hmq : m ≤ m * (q / m) := by
        calc
          m = m * 1 := by omega
          _ ≤ m * (q / m) :=
            Nat.mul_le_mul_left m (by omega)

      calc
        k = m := hk
        _ ≤ m * (q / m) := hmq
        _ = q := hqeq

    · have hklt : k < m := by omega
      rw [Nat.mod_eq_of_lt hklt] at hrem
      calc
        k = q % m := hrem
        _ ≤ q := Nat.mod_le q m

  have hbound : k * B ≤ A := by
    calc
      k * B ≤ q * B :=
        Nat.mul_le_mul_right B hkq
      _ = B * q := Nat.mul_comm _ _
      _ = A := hq.symm

  change ∃ j : ℕ,
    1 ≤ j ∧
    j ≤ m ∧
    (j : ZMod m) * (B : ZMod m) = (A : ZMod m) ∧
    j * B ≤ A

  exact ⟨k, hk1, hkm, hmod, hbound⟩

/-! ## 9. Stopping implies non-divisibility -/

theorem cannot_perform_step_implies_not_divisible
    (A B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (hB : 0 < B)
    (hA : 0 < A)
    (hstop : ¬ canPerformStep A B m) :
    ¬ B ∣ A := by
  intro hdiv
  exact hstop
    (divisible_implies_canPerformStep A B m hm hcop hB hA hdiv)

/-! ## 10. The step relation -/

def algorithmStepRelation (B m A' A : ℕ) : Prop :=
  ∃ k : ℕ,
    1 ≤ k ∧
    k ≤ m ∧
    (k : ZMod m) * (B : ZMod m) = (A : ZMod m) ∧
    k * B ≤ A ∧
    A' = nextValue A B m k

theorem algorithmStepRelation_decreases
    (B m A A' : ℕ)
    (hm : 1 < m)
    (hB : 0 < B)
    (hstep : algorithmStepRelation B m A' A) :
    A' < A := by

  obtain ⟨k, hk1, hkm, hmod, hbound, hnext⟩ := hstep

  have hprod : 0 < k * B :=
    Nat.mul_pos (by omega) hB

  rw [hnext]

  exact algorithm_step_strict_decrease
    A B m k hm hbound hprod

/-! ## 11. Termination -/

theorem algorithm_terminates
    (B m : ℕ)
    (hm : 1 < m)
    (hB : 0 < B) :
    ∀ A : ℕ, Acc (algorithmStepRelation B m) A := by

  intro A

  induction A using Nat.strong_induction_on with
  | ind A ih =>
      apply Acc.intro
      intro A' hstep

      have hdecrease :
          A' < A :=
        algorithmStepRelation_decreases
          B m A A' hm hB hstep

      exact ih A' hdecrease

/-! ## 12. Reaching zero in finitely many steps -/

inductive AlgorithmReachesZero (B m : ℕ) : ℕ → Prop where
  | zero :
      AlgorithmReachesZero B m 0
  | step {A A' : ℕ} :
      algorithmStepRelation B m A' A →
      AlgorithmReachesZero B m A' →
      AlgorithmReachesZero B m A

/-! ## 13. Reaching zero implies divisibility -/

theorem reaches_zero_implies_divisible
    (B m A : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m) :
    AlgorithmReachesZero B m A → B ∣ A := by

  intro hreach

  induction hreach with
  | zero =>
      exact Nat.dvd_zero B

  | @step Aprev Anext hstep hreach ih =>
      obtain ⟨k, hk1, hkm, hmod, hbound, hnext⟩ := hstep

      have hmpos : 0 < m := by omega

      have hpreserve :
          (B ∣ Aprev) ↔
          (B ∣ nextValue Aprev B m k) :=
        algorithm_step_preserves_divisibility_from_representative
          Aprev B m k hmpos hcop hbound hmod

      rw [hnext] at ih

      exact hpreserve.mpr ih

/-! ## 14. Divisibility implies reaching zero -/

theorem divisible_implies_reaches_zero
    (B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (hB : 0 < B) :
    ∀ A : ℕ, B ∣ A → AlgorithmReachesZero B m A := by

  intro A
  induction A using Nat.strong_induction_on with
  | ind A ih =>
      intro hdiv

      by_cases hA : A = 0

      · subst A
        exact AlgorithmReachesZero.zero

      · have hApos : 0 < A := by omega

        have hstep :
            canPerformStep A B m :=
          divisible_implies_canPerformStep
            A B m hm hcop hB hApos hdiv

        obtain ⟨k, hk1, hkm, hmod, hbound⟩ := hstep

        have hnextdiv :
            B ∣ nextValue A B m k :=
          (algorithm_step_preserves_divisibility_from_representative
            A B m k (by omega) hcop hbound hmod).mp hdiv

        have hprod : 0 < k * B :=
          Nat.mul_pos (by omega) hB

        have hdecrease :
            nextValue A B m k < A :=
          algorithm_step_strict_decrease
            A B m k hm hbound hprod

        have hrecursive :
            AlgorithmReachesZero B m (nextValue A B m k) :=
          ih (nextValue A B m k) hdecrease hnextdiv

        exact AlgorithmReachesZero.step
          (show algorithmStepRelation B m
            (nextValue A B m k) A from
              ⟨k, hk1, hkm, hmod, hbound, rfl⟩)
          hrecursive

/-! ## 15. Main correctness theorem -/

theorem algorithm_correctness
    (B m A : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (hB : 0 < B) :
    AlgorithmReachesZero B m A ↔ B ∣ A := by

  constructor

  · exact reaches_zero_implies_divisible B m A hm hcop

  · exact divisible_implies_reaches_zero B m hm hcop hB A

/-! ## 16. Verification of the main result -/


/-!
# Deterministic Divisibility Algorithm

This section constructs an executable version of the divisibility
algorithm and proves that its output is correct.

The algorithm is based on the unique representative k satisfying

    1 ≤ k ≤ m
    k * B ≡ A (mod m)

where the zero residue is represented by k = m.

At each iteration, if k * B ≤ A, the next value is

    A_next = (A - k * B) / m

Otherwise, the algorithm stops and returns false.

The main result is:

    algorithmDecides A B m = true ↔ B ∣ A

under the assumptions m > 1, gcd(B,m) = 1, and B > 0.
-/


/-!
## 1. Deterministic representative

The coprimality condition ensures that B has a multiplicative
inverse in ZMod m.

We use this inverse to calculate the unique residue z satisfying

    z * B = A  (mod m).

The representative is chosen in the interval [1,m].
In particular, residue zero is represented by m.
-/

def algorithmRepresentative
    (A B m : ℕ)
    (hcop : Nat.Coprime B m) : ℕ :=

  let u : (ZMod m)ˣ := ZMod.unitOfCoprime B hcop
  let z : ZMod m := (A : ZMod m) * ↑(u⁻¹)

  if z.val = 0 then m else z.val


/-!
The representative satisfies three essential properties:

1. It is positive.
2. It does not exceed m.
3. Its product with B is congruent to A modulo m.
-/

theorem algorithmRepresentative_spec
    (A B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m) :
    1 ≤ algorithmRepresentative A B m hcop ∧
    algorithmRepresentative A B m hcop ≤ m ∧
    (algorithmRepresentative A B m hcop : ZMod m) *
      (B : ZMod m) = (A : ZMod m) := by

  let _ : NeZero m := ⟨by omega⟩

  let u : (ZMod m)ˣ := ZMod.unitOfCoprime B hcop
  let z : ZMod m := (A : ZMod m) * ↑(u⁻¹)

  have hu : (B : ZMod m) = (u : ZMod m) := by
    exact (ZMod.coe_unitOfCoprime B hcop).symm

  have hz : z * (B : ZMod m) = (A : ZMod m) := by
    dsimp [z]
    rw [hu]
    simp only [mul_assoc, Units.inv_mul, mul_one]

  have hzval : (z.val : ZMod m) = z := by
    exact ZMod.natCast_zmod_val z

  let k : ℕ := if z.val = 0 then m else z.val

  have hkval : (k : ZMod m) = z := by
    by_cases hz0 : z.val = 0
    · have hzzero : z = 0 := by
        simpa [hz0] using hzval.symm
      simp [k, hzzero]
    · simp [k, hz0, hzval]

  have hk1 : 1 ≤ k := by
    dsimp [k]
    split
    · omega
    · have : 0 < z.val := Nat.pos_of_ne_zero ‹z.val ≠ 0›
      omega

  have hkm : k ≤ m := by
    dsimp [k]
    split
    · omega
    · exact Nat.le_of_lt (ZMod.val_lt z)

  have hkeq : k = algorithmRepresentative A B m hcop := by
    rfl

  have hrepval :
      (algorithmRepresentative A B m hcop : ZMod m) = z := by
    simpa [hkeq] using hkval

  exact ⟨
    by simpa [hkeq] using hk1,
    by simpa [hkeq] using hkm,
    by rw [hrepval]; exact hz
  ⟩


/-!
## 2. Deterministic next-step function

The next-step function uses the representative calculated above.

If k * B ≤ A, it performs the algorithmic update.
If this inequality is not satisfied, no valid step is possible
and the function returns none.
-/

def algorithmNext
    (A B m : ℕ)
    (hcop : Nat.Coprime B m) : Option ℕ :=
  let k := algorithmRepresentative A B m hcop
  if k * B ≤ A then
    some (nextValue A B m k)
  else
    none


/-
Every successful step strictly decreases the current value A.

This property guarantees that repeated execution cannot continue
indefinitely.
-/

theorem algorithmNext_decreases
    (A B m : ℕ)
    (hm : 1 < m)
    (hB : 0 < B)
    (hcop : Nat.Coprime B m)
    (A' : ℕ)
    (hnext : algorithmNext A B m hcop = some A') :
    A' < A := by

  unfold algorithmNext at hnext
  dsimp at hnext

  split at hnext
  · rename_i hbound
    injection hnext with hA'
    rw [← hA']

    have hk1 :
        1 ≤ algorithmRepresentative A B m hcop :=
      (algorithmRepresentative_spec A B m hm hcop).1

    have hprod :
        0 < algorithmRepresentative A B m hcop * B :=
      Nat.mul_pos (by omega) hB

    exact algorithm_step_strict_decrease
      A B m
      (algorithmRepresentative A B m hcop)
      hm hbound hprod

  · simp at hnext


/-
A successful deterministic step is also a valid step of the
abstract algorithmStepRelation.

This connects the executable implementation to the abstract
mathematical algorithm proved correct earlier.
-/

theorem algorithmNext_correct
    (A B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (A' : ℕ)
    (hnext : algorithmNext A B m hcop = some A') :
    algorithmStepRelation B m A' A := by

  unfold algorithmNext at hnext
  dsimp at hnext

  split at hnext
  · rename_i hbound
    injection hnext with hA'
    subst A'

    have hrep :=
      algorithmRepresentative_spec A B m hm hcop

    refine ⟨
      algorithmRepresentative A B m hcop,
      hrep.1,
      hrep.2.1,
      hrep.2.2,
      hbound,
      rfl
    ⟩

  · simp at hnext


/-
If the deterministic next-step function returns none, then A
cannot be divisible by B.

Indeed, divisibility would guarantee the existence of a valid
representative satisfying the required bound.
-/

theorem algorithmNext_none_implies_not_divisible
    (A B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (hB : 0 < B)
    (hA : 0 < A)
    (hstop : algorithmNext A B m hcop = none) :
    ¬ B ∣ A := by

  intro hdiv

  obtain ⟨k, hk1, hkm, hmod, hbound⟩ :=
    divisible_implies_canPerformStep
      A B m hm hcop hB hA hdiv

  have hrep :=
    algorithmRepresentative_spec A B m hm hcop

  have hkeq :
      k = algorithmRepresentative A B m hcop :=
    unique_algorithm_representative
      B m k (algorithmRepresentative A B m hcop)
      hm hcop hk1 hkm hrep.1 hrep.2.1
      (hmod.trans hrep.2.2.symm)

  have hbound' :
      algorithmRepresentative A B m hcop * B ≤ A := by
    simpa [hkeq] using hbound

  have hsome :
      algorithmNext A B m hcop =
        some (nextValue A B m
          (algorithmRepresentative A B m hcop)) := by
    simp [algorithmNext, hbound']

  rw [hstop] at hsome
  contradiction


/-
Divisibility is preserved in both directions by every successful
deterministic step:

    B ∣ A ↔ B ∣ A'

This follows from the corresponding preservation theorem for
the abstract algorithm.
-/

theorem algorithmNext_preserves_divisibility
    (A B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (A' : ℕ)
    (hnext : algorithmNext A B m hcop = some A') :
    (B ∣ A) ↔ (B ∣ A') := by

  have hstep :=
    algorithmNext_correct A B m hm hcop A' hnext

  obtain ⟨k, hk1, hkm, hmod, hbound, hvalue⟩ := hstep

  rw [hvalue]

  exact algorithm_step_preserves_divisibility_from_representative
    A B m k (by omega) hcop hbound hmod


/-
## 3. Executable Boolean decision algorithm

The algorithm repeatedly applies algorithmNext.

There are three possible situations:

1. If A = 0, return true.
2. If no valid next step exists, return false.
3. If a valid next value A' exists, repeat the algorithm with A'.

Termination follows from the strict decrease proved above.
-/

def algorithmDecides
    (A B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (hB : 0 < B) : Bool :=
  if _hA : A = 0 then
    true
  else
    match _hstepResult : algorithmNext A B m hcop with
    | none => false
    | some A' =>
        algorithmDecides A' B m hm hcop hB
termination_by A
decreasing_by
  exact algorithmNext_decreases
    A B m hm hB hcop A' _hstepResult


/-
## 4. Correctness of the executable algorithm

We prove that the Boolean algorithm returns true exactly when
B divides A.

The proof uses strong induction on A.

Forward direction:
If the algorithm returns true, it either started at zero or
reached a smaller value A' for which B divides A'. Divisibility
preservation then gives B ∣ A.

Reverse direction:
If B divides A and A is positive, a valid step must exist.
The next value A' is smaller and remains divisible by B.
The induction hypothesis therefore guarantees that the
recursive algorithm returns true.
-/

theorem algorithmDecides_correct
    (B m : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (hB : 0 < B) :
    ∀ A : ℕ,
      algorithmDecides A B m hm hcop hB = true ↔ B ∣ A := by

  intro A
  induction A using Nat.strong_induction_on with
  | ind A ih =>

      constructor

      -- Forward direction: true output implies divisibility.
      · intro hresult

        by_cases hA : A = 0

        · subst A
          exact Nat.dvd_zero B

        · have hApos : 0 < A := by omega

          rw [algorithmDecides.eq_1] at hresult
          rw [dite_eq_right hA] at hresult

          cases hnext : algorithmNext A B m hcop with
          | none =>
              rw [hnext] at hresult
              cases hresult

          | some A' =>
              rw [hnext] at hresult

              have hlt : A' < A :=
                algorithmNext_decreases
                  A B m hm hB hcop A' hnext

              have hdivNext : B ∣ A' :=
                (ih A' hlt).mp hresult

              exact
                (algorithmNext_preserves_divisibility
                  A B m hm hcop A' hnext).mpr hdivNext

      -- Reverse direction: divisibility implies true output.
      · intro hdiv

        by_cases hA : A = 0

        · subst A
          rw [algorithmDecides.eq_1]
          rw [dite_eq_left rfl]

        · have hApos : 0 < A := by omega

          cases hnext : algorithmNext A B m hcop with
          | none =>
              have hnotdiv :=
                algorithmNext_none_implies_not_divisible
                  A B m hm hcop hB hApos hnext

              exact False.elim (hnotdiv hdiv)

          | some A' =>
              have hlt : A' < A :=
                algorithmNext_decreases
                  A B m hm hB hcop A' hnext

              have hdivNext : B ∣ A' :=
                (algorithmNext_preserves_divisibility
                  A B m hm hcop A' hnext).mp hdiv

              have hresult' :
                  algorithmDecides A' B m hm hcop hB = true :=
                (ih A' hlt).mpr hdivNext

              rw [algorithmDecides.eq_1]
              rw [dite_eq_right hA]
              rw [hnext]
              exact hresult'


/-
  Determinism of the next algorithmic step.

  For fixed A, B and m, the function algorithmNext can produce
  at most one next state.

  If two evaluations both return a successful result, their
  resulting states must be equal.

  This follows because algorithmNext is a deterministic function.
-/
theorem algorithmNext_deterministic
    (A B m : ℕ)
    (hcop : Nat.Coprime B m)
    (A₁ A₂ : ℕ)
    (h₁ : algorithmNext A B m hcop = some A₁)
    (h₂ : algorithmNext A B m hcop = some A₂) :
    A₁ = A₂ := by

  -- Replace the first evaluation in the second equality
  -- using the fact that both evaluations return successful results.
  rw [h₁] at h₂

  -- Injectivity of Option.some implies that the returned
  -- values must be equal.
  injection h₂

/-
  Equivalence between the executable algorithm and the
  abstract inductive specification.

  The executable algorithm returns true exactly when the
  abstract algorithm can reach zero.

  This theorem connects the Boolean implementation
  algorithmDecides with the mathematical relation
  AlgorithmReachesZero.
-/

theorem algorithmDecides_iff_reachesZero
    (B m A : ℕ)
    (hm : 1 < m)
    (hcop : Nat.Coprime B m)
    (hB : 0 < B) :
    algorithmDecides A B m hm hcop hB = true ↔
      AlgorithmReachesZero B m A := by

  -- Replace the Boolean result with the equivalent
  -- divisibility condition using executable correctness.
  rw [algorithmDecides_correct B m hm hcop hB A]

  -- Apply the abstract algorithm's correctness theorem
  -- in the reverse direction.
  exact (algorithm_correctness B m A hm hcop hB).symm

/-!
## Final theorem summary

The following declarations summarize the mathematical results
proved in this development.
-/

-- Existence and uniqueness of the modular representative.
#check exists_correct_algorithm_representative
#check unique_algorithm_representative
#check existsUnique_algorithm_representative

-- Divisibility is preserved by one algorithmic step.
#check divisibility_equivalent
#check algorithm_step_preserves_divisibility
#check algorithm_step_preserves_divisibility_from_representative

-- Every valid step strictly decreases the current value.
#check algorithm_step_strict_decrease
#check permitted_step_decreases

-- Divisibility guarantees that a valid step exists.
#check divisible_implies_canPerformStep

-- If no step is possible, divisibility does not hold.
#check cannot_perform_step_implies_not_divisible

-- The abstract algorithm terminates.
#check algorithm_terminates

-- Abstract reachability and correctness.
#check reaches_zero_implies_divisible
#check divisible_implies_reaches_zero
#check algorithm_correctness

-- Deterministic implementation.
#check algorithmRepresentative
#check algorithmRepresentative_spec
#check algorithmNext
#check algorithmNext_decreases
#check algorithmNext_correct

-- Deterministic step preserves divisibility.
#check algorithmNext_none_implies_not_divisible
#check algorithmNext_preserves_divisibility

-- Executable Boolean algorithm and its correctness.
#check algorithmDecides
#check algorithmDecides_correct
