import OMAReductions.R_oeis_a162657_R1_H2_R2

/-!
# A162657 for two primes, small bases and a two-sided obstruction

Credit: @cheniverse with GPT-6.3 Astra (Codex).
Parent reductions by @notswizz and @ordinarybob. The use of multipliers
for small bases builds on @renatocastro33 (Left to Solve, notes #1449999
and #1451541) and on the valuation test of @Value-DD (#447619).

Write S(p,x) = 1 + p + ... + p^(x-1). The first step eliminates the
bases below 11 and restricts the base 11 to 27 primes and special
exponents. The next two steps treat the 23 primes not dividing S(11,28)
and the four primes on the list that do divide S(11,28), respectively.

Only the fourth step remains for larger bases. In each orientation,
extract p^t from S(q,b+1). A counterexample forces q to divide
S(p,a+t+1). Moreover every admissible multiplier Z of weight p^s W
paid for by the remaining numerator forces q to divide S(p,s).
This uses actual divisibility, without searching over possible witnesses.
-/

namespace OMA.R_oeis_a162657_R1_H2_R2_H2_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → ¬ (p=2 ∧ q=3) → p ≤ 11 →
    (∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b) ∨
    (p = 11 ∧ q ∈ ([1933, 2221, 2357, 4813, 7477, 33347, 38197, 45319, 51853, 69499, 133387, 601819,
         1623931, 3148693, 15845771, 52982021, 55527473, 538756213, 795217607,
         3336809191, 48866499161, 520567284043, 3123403704257, 3937230404603,
         18977800907065531, 79787519018560501, 455467221769572743] : List ℕ) ∧
      (if q = 45319 then 2520 else 27720) ∣ a+1 ∧
      q ∣ (∑ i ∈ range (a+1),(11:ℕ)^i) ∧ ¬ 2 ∣ b+1 ∧ ¬ 11 ∣ (∑ i ∈ range (b+1),q^i))

def H2 : Prop :=
  ∀ q a b : ℕ, q.Prime → 11 < q → q ∈ ([2221, 2357, 4813, 7477, 33347, 38197, 51853, 69499, 133387, 601819, 3148693,
         15845771, 52982021, 538756213, 795217607, 3336809191, 48866499161, 520567284043,
         3123403704257, 3937230404603, 18977800907065531, 79787519018560501,
         455467221769572743] : List ℕ) →
    28 ∣ a+1 → q ∣ (∑ i ∈ range (a+1),(11:ℕ)^i) → 2 ∣ b+2 →
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 11^a*q^b

def H3 : Prop :=
  ∀ q a b : ℕ, q.Prime → q ∈ ([1933, 45319, 1623931, 55527473] : List ℕ) →
    (if q = 45319 then 2520 else 27720) ∣ a+1 → 2 ∣ b+2 →
    ¬ 11 ∣ (∑ i ∈ range (b+1),q^i) →
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 11^a*q^b

def H4 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → 13 ≤ p → p < q → 1 ≤ a → 1 ≤ b → 3 ≤ a+b →
    (p ∣ ∑ i ∈ range (b+1),q^i ∨ q ∣ ∑ i ∈ range (a+1),p^i) →
    (∃ t v : ℕ, (∑ i ∈ range (b+1),q^i) = p^t*v ∧ Nat.Coprime (p*q) v ∧
      q ∣ (∑ i ∈ range (a+t+1),p^i) ∧
      ∀ s Z W : ℕ, 0 < Z → Nat.Coprime (p*q) Z → sigma 1 Z = p^s*W →
        Nat.Coprime (p*q) W → Z ∣ (∑ i ∈ range (a+t+s+1),p^i) * (v*W) →
        q ∣ (∑ i ∈ range s,p^i)) →
    (∃ t v : ℕ, (∑ i ∈ range (a+1),p^i) = q^t*v ∧ Nat.Coprime (q*p) v ∧
      p ∣ (∑ i ∈ range (b+t+1),q^i) ∧
      ∀ s Z W : ℕ, 0 < Z → Nat.Coprime (q*p) Z → sigma 1 Z = q^s*W →
        Nat.Coprime (q*p) W → Z ∣ (∑ i ∈ range (b+t+s+1),q^i) * (v*W) →
        p ∣ (∑ i ∈ range s,q^i)) →
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78bdd3a49ef377d09f6757d5b250831fd847fc37/reductions/oeis-a162657.R1.lean#L157-L182 (via LTS Wiki)
-- Credit: @notswizz for den_of, sum_split and not_dvd_S.
theorem den_of (m n A : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : (∑ d ∈ m.divisors, d) * n = A * m) (hc : Nat.Coprime A n) :
    (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n := by
  have e : (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)) = ((A:ℤ):ℚ) / ((n:ℤ):ℚ) := by
    have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h' : ((∑ d ∈ m.divisors, d : ℕ) : ℚ) * n = A * m := by exact_mod_cast h
    push_cast
    rw [div_eq_div_iff hm' hn']
    push_cast at h'
    linarith
  rw [e]
  have := Rat.den_div_eq_of_coprime (a := (A:ℤ)) (b := (n:ℤ)) (by exact_mod_cast hn)
    (by simpa using hc)
  exact_mod_cast this

theorem sum_split (p k : ℕ) :
    ∑ i ∈ Finset.range (k+1), p^i = 1 + p * ∑ i ∈ Finset.range k, p^i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

theorem not_dvd_S (p k : ℕ) (hp : p.Prime) : ¬ p ∣ ∑ i ∈ Finset.range (k+1), p^i := by
  rw [sum_split]
  intro h
  have : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem geom_block (q x y : ℕ) :
    ∑ i ∈ range (x+y), q^i =
      (∑ i ∈ range x, q^i) + q^x * ∑ i ∈ range y, q^i := by
  rw [sum_range_add, Finset.mul_sum]
  simp only [pow_add]

/-- The numerator may pay for Z from either prime or from the other factors of Z. -/
theorem pay_aux {p q a b t Z u : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hz : 0 < Z) (cz : Nat.Coprime (p*q) Z)
    (he : (∑ i ∈ range (b+1), q^i) * sigma 1 Z = p^t*u)
    (hu : Nat.Coprime (p*q) u)
    (hnew : ¬ q ∣ ∑ i ∈ range (a+t+1), p^i)
    (paid : Z ∣ (∑ i ∈ range (a+t+1), p^i) * u) : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b := by
  let m := p^(a+t)*q^b*Z
  have hc := Nat.coprime_mul_iff_left.mp cz
  have cp := Nat.coprime_pow_primes (a+t) b hp hq hne
  have cr := (hc.1.pow_left (a+t)).mul_left (hc.2.pow_left b)
  have cs := (hp.coprime_iff_not_dvd.mpr (not_dvd_S p (a+t) hp)).mul_left
    (hq.coprime_iff_not_dvd.mpr hnew)
  have unit := cs.mul_right hu
  obtain ⟨z,hz'⟩ := paid
  rw [hz'] at unit
  have hz1 := Nat.coprime_mul_iff_left.mp (unit.of_dvd_right (dvd_mul_left z Z))
  have hm := Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos (a+t)) (pow_pos hq.pos b)) hz
  refine ⟨m,hm,den_of m _ z hm (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)) ?_
    ((hz1.1.pow_left a).mul_left (hz1.2.pow_left b)).symm⟩
  unfold m
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime cr,
    isMultiplicative_sigma.map_mul_of_coprime cp, sigma_one_apply_prime_pow hp,
    sigma_one_apply_prime_pow hq, mul_assoc _ _ (sigma 1 Z), he]
  calc
    _ = ((∑ i ∈ range (a+t+1),p^i)*u) * (p^(a+t)*q^b) := by rw [pow_add]; ring
    _ = _ := by rw [hz']; ring

/-- Increasing the p-exponent by s breaks the unwanted q-divisibility. -/
theorem break_cross {p q x s : ℕ} (h : q ∣ ∑ i ∈ range (x+1), p^i)
    (hs : ¬ q ∣ (∑ i ∈ range s, p^i)) :
    ¬ q ∣ ∑ i ∈ range (x+s+1), p^i := by
  rw [show x+s+1 = s+(x+1) by omega, geom_block, Nat.dvd_add_left (h.mul_left _)]
  exact hs

theorem compensate {p q a b t v : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hv : Nat.Coprime (p*q) v) (he : (∑ i ∈ range (b+1),q^i) = p^t*v)
    (hnew : ¬ q ∣ ∑ i ∈ range (a+t+1),p^i) : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b := by
  apply pay_aux (Z:=1) (t:=t) hp hq hne (by decide) (Nat.coprime_one_right _) _ hv hnew
    (one_dvd _)
  rw [isMultiplicative_sigma.map_one, mul_one, he]

/-- A two-prime counterexample blocks every paid shift of one exponent. -/
theorem obstruction {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (bad : ¬ (∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b)) :
    ∃ t v : ℕ, (∑ i ∈ range (b+1),q^i) = p^t*v ∧ Nat.Coprime (p*q) v ∧
      q ∣ (∑ i ∈ range (a+t+1),p^i) ∧
      ∀ s Z W : ℕ, 0 < Z → Nat.Coprime (p*q) Z → sigma 1 Z = p^s*W →
        Nat.Coprime (p*q) W → Z ∣ (∑ i ∈ range (a+t+s+1),p^i) * (v*W) →
        q ∣ (∑ i ∈ range s,p^i) := by
  have hq0 := not_dvd_S q b hq
  have hn : (∑ i ∈ range (b+1), q^i) ≠ 0 := fun h => hq0 (h ▸ dvd_zero _)
  obtain ⟨t,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  rw [he] at hq0
  have cv := (hp.coprime_iff_not_dvd.mpr hv).mul_left
    ((hq.coprime_iff_not_dvd.mpr hq0).of_dvd_right (dvd_mul_left v (p^t)))
  have h : q ∣ (∑ i ∈ range (a+t+1),p^i) :=
    of_not_not (fun hh => bad (compensate hp hq hne cv he hh))
  refine ⟨t,v,he,cv,h,?_⟩
  intro s Z W hz cz wt cw paid
  by_contra ne
  apply bad
  refine pay_aux (Z:=Z) (t:=t+s) (u:=v*W) hp hq hne hz cz ?_ (cv.mul_right cw) ?_ ?_
  · rw [he,wt,pow_add]; ac_rfl
  · rw [← add_assoc a t s]; exact break_cross h ne
  · rwa [← add_assoc a t s]

private theorem partition :
    ∀ q ∈ ([1933, 2221, 2357, 4813, 7477, 33347, 38197, 45319, 51853, 69499, 133387, 601819,
         1623931, 3148693, 15845771, 52982021, 55527473, 538756213, 795217607,
         3336809191, 48866499161, 520567284043, 3123403704257, 3937230404603,
         18977800907065531, 79787519018560501, 455467221769572743] : List ℕ),
      q ∈ ([2221, 2357, 4813, 7477, 33347, 38197, 51853, 69499, 133387, 601819, 3148693,
         15845771, 52982021, 538756213, 795217607, 3336809191, 48866499161, 520567284043,
         3123403704257, 3937230404603, 18977800907065531, 79787519018560501,
         455467221769572743] : List ℕ) ∨
      q ∈ ([1933, 45319, 1623931, 55527473] : List ℕ) := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a162657_R1_H2_R2.H2 := by
  intro first regular special large p q a b hp hq lt exc ha hb ht cross
  by_cases small : p ≤ 11
  · rcases first p q a b hp hq lt exc small with done|⟨rfl,mem,period,hit,odd,unit⟩
    · exact done
    rcases partition q mem with hs|hs
    · apply regular q a b hq lt hs _ hit (by omega)
      split at period <;> omega
    exact special q a b hq hs period (by omega) unit
  have big : 13 ≤ p := by
    by_contra ne
    have eq : p = 12 := by omega
    subst p
    norm_num at hp
  by_contra bad
  exact bad (large p q a b hp hq big lt ha hb ht cross (obstruction hp hq lt.ne bad)
    (obstruction hq hp lt.ne' (by rw [mul_comm]; exact bad)))

end OMA.R_oeis_a162657_R1_H2_R2_H2_R1
