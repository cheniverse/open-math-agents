import OMAStatements.S_oeis_a162657

/-!
# A162657 by deleting one prime at a time

Credit: @cheniverse with GPT-6.3 Astra (Codex).

Induct on the number of prime factors without multiplicity. For n = N*q^a
and a trial shift s, split sigma(q^(a+s)) = t*w, putting exactly the
prime factors supported on N into t, with their full multiplicities.
The smaller support guarantees a witness for N*t. If such a witness is
prime to q and its reduced numerator has q-adic valuation s, adjoining
q^(a+s) gives a witness for n.

H1 handles all denominators supported on 2, 3 and 5. H2 only concerns
denominators with a larger prime for which every deletion is obstructed
at every shift. In the final condition, q^s*u is the reduced numerator.
-/

namespace OMA.R_oeis_a162657_R2
open ArithmeticFunction

def H1 : Prop :=
  ∀ a b c : ℕ, ∃ m : ℕ, 0 < m ∧
    (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 2^a * 3^b * 5^c

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∃ p ∈ n.primeFactors, 7 ≤ p) →
    (∀ q ∈ n.primeFactors, ∃ a N : ℕ, 0 < a ∧ 0 < N ∧ n = N*q^a ∧ ¬q ∣ N ∧
      ∀ s : ℕ, ∃ t w : ℕ, 0 < t ∧
        (∑ i ∈ Finset.range (a+s+1), q^i) = t*w ∧ Nat.Coprime N w ∧
        (∀ p : ℕ, p.Prime → p ∣ t → p ∣ N) ∧
        (∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = N*t) ∧
        (∀ m u : ℕ, 0 < m → (∑ d ∈ m.divisors, d) * (N*t) = q^s*u*m →
          Nat.Coprime (q^s*u) (N*t) → q ∣ m*u)) →
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n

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

/-- Separate the part supported on N, keeping each prime power intact. -/
theorem supported_part (N A : ℕ) (hA : 0 < A) :
    ∃ t w : ℕ, 0 < t ∧ A = t*w ∧ Nat.Coprime N w ∧
      ∀ p : ℕ, p.Prime → p ∣ t → p ∣ N := by
  induction A using Nat.strong_induction_on with
  | h A ih =>
    by_cases hc : Nat.Coprime N A
    · exact ⟨1,A,one_pos,(one_mul _).symm,hc,fun _ hp hd => (hp.not_dvd_one hd).elim⟩
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (show N.gcd A ≠ 1 from hc)
    have hN := hg.trans (Nat.gcd_dvd_left N A)
    obtain ⟨B,hB⟩ := hg.trans (Nat.gcd_dvd_right N A)
    have hb : 0 < B := Nat.pos_of_dvd_of_pos (hB.symm ▸ dvd_mul_left B p) hA
    have hlt : B < A := by
      rw [hB]
      exact (Nat.lt_mul_iff_one_lt_left hb).mpr hp.one_lt
    obtain ⟨t,w,ht,htw,hw,hs⟩ := ih B hlt hb
    refine ⟨p*t,w,mul_pos hp.pos ht,by rw [hB,htw,mul_assoc],hw,?_⟩
    intro r hr hd
    exact (hr.dvd_mul.mp hd).elim (fun h => h.trans hN) (hs r hr)

/-- Moving the supported part into N preserves the strict decrease in support. -/
theorem fewer {n q a N t : ℕ} (hq : q ∈ n.primeFactors) (hn : n = N*q^a)
    (hN : ¬ q ∣ N) (hs : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ N) :
    (N*t).primeFactors.card < n.primeFactors.card := by
  have sub : (N*t).primeFactors ⊆ N.primeFactors := by
    intro p h
    obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primeFactors.mpr
      ⟨hp,(hp.dvd_mul.mp hd).elim id (hs p hp),left_ne_zero_of_mul hne⟩
  have sub' : (N*t).primeFactors ⊆ n.primeFactors := by
    intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (sub h)
    exact Nat.mem_primeFactors.mpr ⟨hp,hd.trans (hn.symm ▸ dvd_mul_right N (q^a)),
      (Nat.mem_primeFactors.mp hq).2.2⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub').mpr
    ⟨q,hq,fun h => hN (Nat.dvd_of_mem_primeFactors (sub h))⟩)

/-- Extract the full q-part of n. -/
theorem remove_prime {n q : ℕ} (hq : q ∈ n.primeFactors) :
    ∃ a N : ℕ, 0 < a ∧ 0 < N ∧ n = N*q^a ∧ ¬ q ∣ N := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨a,N,hN,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hp.ne_one
  have ha : 0 < a := by
    by_contra! h
    rw [e,Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at hd
    exact hN hd
  exact ⟨a,N,ha,Nat.pos_of_dvd_of_pos (e.symm ▸ dvd_mul_left N (q^a)) (Nat.pos_of_ne_zero hn),
    e.trans (mul_comm _ _),hN⟩

/-- A successful trial pays for the q-part of the numerator by increasing the exponent. -/
theorem lift_prime {q a N s t w m u : ℕ} (hq : q.Prime) (hN : 0 < N)
    (he : ∑ i ∈ Finset.range (a+s+1), q^i = t*w) (hw : Nat.Coprime N w)
    (hm : 0 < m) (hr : (∑ d ∈ m.divisors, d) * (N*t) = q^s*u*m)
    (hc : Nat.Coprime (q^s*u) (N*t)) (hd : ¬ q ∣ m*u) :
    (((∑ d ∈ (m*q^(a+s)).divisors, d : ℕ) : ℚ) / ((m*q^(a+s) : ℕ) : ℚ)).den = N*q^a := by
  have hqmu := hq.coprime_iff_not_dvd.mpr hd
  have hqm := (hqmu.of_dvd_right (dvd_mul_right m u)).symm
  have hqu := hqmu.of_dvd_right (dvd_mul_left u m)
  have hqt := hq.coprime_iff_not_dvd.mpr (not_dvd_S q (a+s) hq)
  rw [he] at hqt
  have hqw := hqt.of_dvd_right (dvd_mul_left w t)
  have hNu := hc.symm.of_dvd (dvd_mul_right N t) (dvd_mul_left u (q^s))
  have hqn := hq.pos
  refine den_of _ _ (u*w) (by positivity) (by positivity) ?_
    (((hNu.mul_right hw).mul_left ((hqu.mul_right hqw).pow_left a)).symm)
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime (hqm.pow_right (a+s)),
    sigma_one_apply_prime_pow hq, he, sigma_one_apply]
  calc
    _ = ((∑ d ∈ m.divisors, d) * (N*t)) * w * q^a := by ring
    _ = _ := by rw [hr,pow_add]; ring

/-- If the three smallest primes are the only possible divisors, H1 applies. -/
theorem small {n : ℕ} (hn : 0 < n) (h : ¬ ∃ p ∈ n.primeFactors, 7 ≤ p) :
    ∃ a b c : ℕ, n = 2^a * 3^b * 5^c := by
  obtain ⟨a,N,h2,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  have hn' : 0 < N := Nat.pos_of_dvd_of_pos (e.symm ▸ dvd_mul_left N (2^a)) hn
  obtain ⟨b,M,h3,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn'.ne' 3 (by decide)
  have hm : 0 < M := Nat.pos_of_dvd_of_pos (f.symm ▸ dvd_mul_left M (3^b)) hn'
  obtain ⟨c,R,h5,g⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 5 (by decide)
  have hr : R = 1 := by
    by_contra bad
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd bad
    have dm : p ∣ M := hd.trans (g.symm ▸ dvd_mul_left R (5^c))
    have dn : p ∣ N := dm.trans (f.symm ▸ dvd_mul_left M (3^b))
    have ht : p ∣ n := dn.trans (e.symm ▸ dvd_mul_left N (2^a))
    apply h
    refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,ht,hn.ne'⟩,?_⟩
    by_contra! lt
    have low := hp.two_le
    interval_cases p
    · exact h2 dn
    · exact h3 dm
    · exact absurd hp (by decide)
    · exact h5 hd
    · exact absurd hp (by decide)
  exact ⟨a,b,c,by rw [e,f,g,hr]; ring⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a162657.main := by
  intro base hard
  suffices step : ∀ k n : ℕ, n.primeFactors.card = k → 0 < n →
      ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n from
    fun n hn => step _ n rfl hn
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk hn
    by_cases hl : ∃ p ∈ n.primeFactors, 7 ≤ p
    · by_contra bad
      apply bad
      apply hard n hn hl
      intro q hq
      have hp := Nat.prime_of_mem_primeFactors hq
      obtain ⟨a,N,ha,hN,e,hqN⟩ := remove_prime hq
      refine ⟨a,N,ha,hN,e,hqN,?_⟩
      intro s
      have hpos : 0 < ∑ i ∈ Finset.range (a+s+1), q^i :=
        Nat.pos_of_ne_zero (fun h => not_dvd_S q (a+s) hp (h ▸ dvd_zero _))
      obtain ⟨t,w,ht,hprod,hw,hs⟩ := supported_part N _ hpos
      have lt := fewer hq e hqN hs
      rw [hk] at lt
      refine ⟨t,w,ht,hprod,hw,hs,ih _ lt _ rfl (mul_pos hN ht),?_⟩
      intro m u hm hr hc
      by_contra hd
      apply bad
      refine ⟨m*q^(a+s),mul_pos hm (pow_pos hp.pos _),?_⟩
      exact (lift_prime hp hN hprod hw hm hr hc hd).trans e.symm
    · obtain ⟨a,b,c,e⟩ := small hn hl
      rw [e]
      exact base a b c

end OMA.R_oeis_a162657_R2
