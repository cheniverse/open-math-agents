import OMAReductions.R_oeis_a277439_R1

/-!
# A large prime factor excludes equality in OEIS A277439

Credit: @cheniverse
Source: https://oeis.org/A277439

The valuation of an earlier term can propagate only inside a narrow interval
around a multiple of the prime. Below the prime's square, this isolates the
contributions from divisors of a neighbor and of its translate by two.
-/

namespace A277439

open Finset OMA.S_oeis_a277439

private theorem c_one : c 1 = 1 := by rw [c]; norm_num

private def term (n m i : ℕ) : ℚ :=
  if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1

private theorem product_eq (n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) (hle : m ≤ n+1) :
    ∏ i ∈ Icc 1 (n-1), term n m i = ∏ d ∈ m.properDivisors, c d := by
  have active {i : ℕ} (h : term n m i ≠ 1) : m / (i+1) < n ∧ i+1 ∣ m := by
    by_contra! h'
    unfold term at h
    split at h <;> simp_all
  have val {i : ℕ} (h : term n m i ≠ 1) : term n m i = c (m / (i+1)) := by
    simp [term, (active h).1, (active h).2]
  have factor {i : ℕ} (h : term n m i ≠ 1) : m / (i+1) * (i+1) = m :=
    Nat.div_mul_cancel (active h).2
  apply prod_bij_ne_one (fun i _ _ => m / (i+1))
  · intro i hi h
    have hi' := (mem_Icc.mp hi).1
    exact (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).2
      ⟨i+1, by omega, (factor h).symm⟩
  · intro i hi h j hj h' heq
    have hpos : 0 < m / (i+1) := by
      apply Nat.pos_of_ne_zero
      intro h0
      have e := factor h
      rw [h0, zero_mul] at e
      omega
    have same : m / (i+1) * (i+1) = m / (i+1) * (j+1) := by
      calc
        _ = m := factor h
        _ = m / (j+1) * (j+1) := (factor h').symm
        _ = _ := by rw [heq]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hpos same)
  · intro d hd hv
    obtain ⟨q, hq, hmul⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 hd
    have hdpos := Nat.pos_of_mem_properDivisors hd
    have hd2 : 2 ≤ d := by
      by_contra! h
      exact hv (by simpa [show d = 1 by omega] using c_one)
    have hdn : d < n := by have := Nat.mul_le_mul_left d (show 2 ≤ q by omega); omega
    have hqn : q ≤ n := by have := Nat.mul_le_mul_right q hd2; omega
    have hq' : q-1+1=q := by omega
    have hdiv : m / q = d := by rw [hmul, Nat.mul_div_cancel _ (by omega)]
    have hterm : term n m (q-1) = c d := by
      have hqm : q ∣ m := ⟨d, by simpa [Nat.mul_comm] using hmul⟩
      simp [term, hq', hdiv, hdn, hqm]
    exact ⟨q-1, mem_Icc.mpr ⟨by omega, by omega⟩, hterm ▸ hv, by simpa [hq'] using hdiv⟩
  · intro i _ h
    exact val h

private theorem recurrence {n : ℕ} (hn : 2 ≤ n) :
    c n = (n : ℚ) / (∏ d ∈ (n+1).properDivisors, c d) /
      (∏ d ∈ (n-1).properDivisors, c d) := by
  conv_lhs => rw [c]
  change (n : ℚ) / (∏ i ∈ Icc 1 (n-1), term n (n+1) i) /
    (∏ i ∈ Icc 1 (n-1), term n (n-1) i) = _
  rw [product_eq n (n+1) hn (by omega) (by omega), product_eq n (n-1) hn (by omega) (by omega)]

private theorem child_lt {n m d : ℕ} (hn : 2 ≤ n) (hm : m ≤ n+1)
    (hd : d ∈ m.properDivisors) : d < n := by
  have hpos := Nat.one_lt_of_mem_properDivisors hd
  obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 hd
  have := Nat.mul_le_mul_left d (show 2 ≤ q by omega)
  omega

private theorem c_pos (n : ℕ) (hn : 0 < n) : 0 < c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1, c_one]
    · have hn2 : 2 ≤ n := by omega
      have each (m : ℕ) (hm : m ≤ n+1) : 0 < ∏ d ∈ m.properDivisors, c d :=
        Finset.prod_pos (fun d hd => ih d (child_lt hn2 hm hd) (Nat.pos_of_mem_properDivisors hd))
      rw [recurrence hn2]
      exact div_pos (div_pos (by positivity) (each _ (by omega))) (each _ (by omega))

private abbrev V (p n : ℕ) := padicValRat p (c n)
private abbrev S (p m : ℕ) := ∑ d ∈ m.properDivisors, V p d

private theorem val_prod (p : ℕ) [Fact p.Prime] (s : Finset ℕ)
    (hs : ∀ d ∈ s, 0 < d) : padicValRat p (∏ d ∈ s, c d) = ∑ d ∈ s, V p d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicValRat.one]
  | insert d s hd ih =>
    have hs' : ∀ j ∈ s, 0 < j := fun j hj => hs j (mem_insert_of_mem hj)
    rw [prod_insert hd, sum_insert hd, padicValRat.mul (c_pos d (hs d (mem_insert_self _ _))).ne']
    · rw [ih hs']
    · exact (Finset.prod_pos (fun j hj => c_pos j (hs' j hj))).ne'

private theorem val_recurrence (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    V p n = (padicValNat p n : ℤ) - S p (n+1) - S p (n-1) := by
  have pos (m : ℕ) : 0 < ∏ d ∈ m.properDivisors, c d :=
    Finset.prod_pos (fun d hd => c_pos d (Nat.pos_of_mem_properDivisors hd))
  unfold V
  rw [recurrence hn, padicValRat.div (div_pos (by positivity) (pos _)).ne' (pos _).ne',
    padicValRat.div (by positivity) (pos _).ne', padicValRat.of_nat,
    val_prod p _ (fun _ hd => Nat.pos_of_mem_properDivisors hd),
    val_prod p _ (fun _ hd => Nat.pos_of_mem_properDivisors hd)]

/-- A nonzero valuation is confined to one of these intervals about a multiple of p. -/
private def Band (p d s : ℕ) : Prop := 0 < s ∧ s*p < d+s ∧ d < s*p+s

private theorem propagate {n m d p s : ℕ} (hd : d ∈ m.properDivisors)
    (hl : n ≤ m+1) (hr : m ≤ n+1) (hs : Band p d s) : ∃ t, Band p n t := by
  obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists
    (Nat.ne_of_gt (lt_trans (by decide) (Nat.one_lt_of_mem_properDivisors hd)))).1 hd
  obtain ⟨hpos,lo,hi⟩ := hs
  refine ⟨s*q, Nat.mul_pos hpos (by omega), ?_, ?_⟩
  · have h := Nat.mul_le_mul_right q (show s*p+1 ≤ d+s by omega)
    nlinarith only [h, hr, hq, e]
  · have h := Nat.mul_le_mul_right q (show d+1 ≤ s*p+s by omega)
    nlinarith only [h, hl, hq, e]

private theorem support (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (h : V p n ≠ 0) :
    ∃ s, Band p n s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : p ∣ n
    · obtain ⟨s,rfl⟩ := hp
      have hs : 0 < s := Nat.pos_of_mul_pos_left hn
      exact ⟨s, hs, by simpa [Nat.mul_comm] using (Nat.lt_add_of_pos_right (n := p*s) hs),
        by simpa [Nat.mul_comm] using (Nat.lt_add_of_pos_right (n := p*s) hs)⟩
    · have hn2 : 2 ≤ n := by
        by_contra! h1
        have hn1 : n = 1 := by omega
        simp [V, hn1, c_one, padicValRat.one] at h
      have nonzero : S p (n+1) ≠ 0 ∨ S p (n-1) ≠ 0 := by
        by_contra! z
        exact h (by rw [val_recurrence p hn2, padicValNat.eq_zero_of_not_dvd hp, z.1, z.2]; simp)
      have descend (m : ℕ) (h₁ : n ≤ m+1) (h₂ : m ≤ n+1) (hz : S p m ≠ 0) :
          ∃ s, Band p n s := by
        obtain ⟨d,hd,hdv⟩ : ∃ d ∈ m.properDivisors, V p d ≠ 0 := by
          by_contra! hall
          exact hz (Finset.sum_eq_zero hall)
        obtain ⟨s,hs⟩ := ih d (child_lt hn2 h₂ hd) (Nat.pos_of_mem_properDivisors hd) hdv
        exact propagate hd h₁ h₂ hs
      exact nonzero.elim (descend _ (by omega) (by omega)) (descend _ (by omega) (by omega))

/-- A contributing divisor near kp must have its quotient dividing k. The
cutoff m ≤ p² forces sq ≤ p, and oddness rules out the borderline q = 2, sq = p. -/
private theorem isolate {p k m d q : ℕ} [Fact p.Prime] (hp : 2 < p)
    (htop : m ≤ p^2) (hl : m ≤ k*p+2) (hr : k*p ≤ m+2)
    (hq : 2 ≤ q) (hm : d*q=m) (hd : 0 < d) (hv : V p d ≠ 0) :
    ∃ s, k = s*q ∧ Band p d s := by
  obtain ⟨s,hs⟩ := support p hd hv
  obtain ⟨_hspos,lo,hi⟩ := hs
  have lower : (s*q)*p+q ≤ m+s*q := by
    have h := Nat.mul_le_mul_right q (show s*p+1 ≤ d+s by omega)
    nlinarith only [h,hm]
  have upper : m+q ≤ (s*q)*p+s*q := by
    have h := Nat.mul_le_mul_right q (show d+1 ≤ s*p+s by omega)
    nlinarith only [h,hm]
  have bound : s*q ≤ p := by
    by_contra! hb
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ s*q by omega)
    have hzp := Nat.mul_le_mul_left z (show 1 ≤ p by omega)
    rw [hz] at lower
    nlinarith only [lower, htop, hzp, hq]
  have gap : s*q+2 < p+q := by
    by_cases h2 : q = 2
    · have hne : s*q ≠ p := by
        intro heq
        have hdiv : 2 ∣ p := ⟨s, by simpa [h2, Nat.mul_comm] using heq.symm⟩
        have hprime : p.Prime := Fact.out
        rcases (Nat.dvd_prime hprime).mp hdiv with h | h <;> omega
      omega
    · omega
  refine ⟨s, ?_, _hspos, lo, hi⟩
  rcases lt_trichotomy k (s*q) with h | h | h
  · have hmul := Nat.mul_le_mul_right p (show k+1 ≤ s*q by omega)
    nlinarith only [lower, hl, hmul, gap]
  · exact h
  · have hmul := Nat.mul_le_mul_right p (show s*q+1 ≤ k by omega)
    nlinarith only [upper, hr, hmul, gap]

private theorem contributing {p k m d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (htop : m ≤ p^2) (hl : m ≤ k*p+2) (hr : k*p ≤ m+2)
    (hd : d ∈ m.properDivisors) (hv : V p d ≠ 0) :
    ∃ q s, 2 ≤ q ∧ m = d*q ∧ k = s*q ∧ 0 < s := by
  have hpos := Nat.one_lt_of_mem_properDivisors hd
  obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 hd
  obtain ⟨s,hs,hb⟩ := isolate hp htop hl hr hq e.symm (Nat.pos_of_mem_properDivisors hd) hv
  exact ⟨q,s,hq,e,hs,hb.1⟩

private theorem divides_gap {q a b t : ℕ} (ha : q ∣ a) (hb : q ∣ b)
    (hgap : a = b+t ∨ a+t = b) : q ∣ t := by
  rcases hgap with h | h
  · exact (by simpa [h] using Nat.dvd_sub ha hb : q ∣ t)
  · exact (by simpa [← h] using Nat.dvd_sub hb ha : q ∣ t)

private theorem adjacent_sum {p k m : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hm : m ≤ p^2) (hnear : m = k*p+1 ∨ m+1 = k*p) : S p m = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  by_contra hv
  obtain ⟨q,s,hq,e,ek,_⟩ := contributing (k := k) hp hm (by rcases hnear with h | h <;> omega)
    (by rcases hnear with h | h <;> omega) hd hv
  have hqm : q ∣ m := Dvd.intro_left d e.symm
  have hqk : q ∣ k := Dvd.intro_left s ek.symm
  have hbad := Nat.le_of_dvd (by decide : 0 < 1) (divides_gap hqm (dvd_mul_of_dvd_left hqk p) hnear)
  omega

private theorem val_multiple {p j : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hj : 0 < j) (hlt : j < p) : V p (j*p) = 1 := by
  have hmin := Nat.mul_le_mul_right p (show 1 ≤ j by omega)
  have hmax := Nat.mul_le_mul_right p (show j+1 ≤ p by omega)
  have h₁ : j*p+1 ≤ p^2 := by nlinarith
  have h₂ : j*p-1 ≤ p^2 := by omega
  rw [val_recurrence p (by nlinarith : 2 ≤ j*p),
    adjacent_sum (k := j) hp h₁ (Or.inl rfl),
    adjacent_sum (k := j) hp h₂ (Or.inr (by omega)),
    padicValNat.mul (by omega : j ≠ 0) (by omega : p ≠ 0),
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hj hlt),
    padicValNat.self (by omega : 1 < p)]
  norm_num

private theorem central_sum {p k : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hk : 0 < k) (hkmax : k ≤ p) : S p (k*p) = (k.properDivisors.card : ℤ) := by
  classical
  have htop : k*p ≤ p^2 := by simpa [pow_two] using Nat.mul_le_mul_right p hkmax
  symm
  calc
    _ = ∑ _ ∈ k.properDivisors, (1 : ℤ) := by simp
    _ = S p (k*p) := by
      apply sum_bij_ne_zero (fun j _ _ => j*p)
      · intro j hj _
        obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hj
        exact Nat.mem_properDivisors.mpr
          ⟨mul_dvd_mul_right hd p, Nat.mul_lt_mul_of_pos_right hl (by omega)⟩
      · intro i _ _ j _ _ e
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) e
      · intro d hd hv
        obtain ⟨q,s,hq,e,ek,hs⟩ := contributing (k := k) hp htop (by omega) (by omega) hd hv
        have ed : d = s*p := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q)
          (by calc d*q = k*p := e.symm
                   _ = (s*p)*q := by rw [ek]; ring)
        have hs' : s ∈ k.properDivisors :=
          (Nat.mem_properDivisors_iff_exists (by omega : k ≠ 0)).2 ⟨q,hq,ek⟩
        exact ⟨s, hs', by norm_num, ed.symm⟩
      · intro j hj _
        exact (val_multiple hp (Nat.pos_of_mem_properDivisors hj)
          (lt_of_lt_of_le (Nat.mem_properDivisors.mp hj).2 hkmax)).symm

private theorem translated_sum {p k m : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hm : 0 < m) (htop : m ≤ p^2) (hnear : m = k*p+2 ∨ m+2 = k*p) :
    S p m = if 2 ∣ k then V p (m/2) else 0 := by
  have single {d : ℕ} (hd : d ∈ m.properDivisors) (hv : V p d ≠ 0) :
      d = m/2 ∧ 2 ∣ k := by
    obtain ⟨q,s,hq,e,ek,_⟩ := contributing (k := k) hp htop (by rcases hnear with h | h <;> omega)
      (by rcases hnear with h | h <;> omega) hd hv
    have hqk : q ∣ k := Dvd.intro_left s ek.symm
    have hq2 := divides_gap (Dvd.intro_left d e.symm : q ∣ m) (dvd_mul_of_dvd_left hqk p) hnear
    have eq : q = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) hq2; omega
    subst q
    exact ⟨by omega, hqk⟩
  split
  next h =>
    have hkp := dvd_mul_of_dvd_left h p
    have h2m : 2 ∣ m := by
      rcases hnear with hm | hm
      · rw [hm]; exact dvd_add hkp (dvd_refl 2)
      · have hs := Nat.dvd_sub hkp (dvd_refl 2)
        simpa [← hm] using hs
    have hc : m/2 ∈ m.properDivisors :=
      (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).2
        ⟨2, by decide, (Nat.div_mul_cancel h2m).symm⟩
    exact Finset.sum_eq_single_of_mem (m/2) hc (fun d hd hne =>
      by_contra fun hv => hne (single hd hv).1)
  next h =>
    exact Finset.sum_eq_zero (fun d hd => by_contra fun hv => h (single hd hv).2)

private theorem divisor_count_grows {j : ℕ} (hj : 0 < j) :
    j.properDivisors.card < (2*j).properDivisors.card := by
  have hjlt : j < 2*j := by omega
  have hdvd : j ∣ 2*j := dvd_mul_left j 2
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · intro d hd
    have h := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨h.1.trans hdvd, h.2.trans hjlt⟩
  · intro e
    have h : j ∈ (2*j).properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd,hjlt⟩
    rw [← e] at h
    exact (Nat.lt_irrefl j) (Nat.mem_properDivisors.mp h).2

private theorem unit_at_center {p k n : ℕ} (hp : 2 ≤ p)
    (hnear : n = k*p+1 ∨ n+1 = k*p) : padicValNat p n = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  have h1 := divides_gap h (dvd_mul_left p k) hnear
  have := Nat.le_of_dvd (by decide : 0 < 1) h1
  omega

/-- The translated contribution can cancel at most the previous divisor count. -/
private theorem bounds (p : ℕ) [Fact p.Prime] (hp : 2 < p) (k : ℕ) :
    ∀ n : ℕ, 0 < k → 2 ≤ n → n+1 ≤ p^2 → (n = k*p+1 ∨ n+1 = k*p) →
      -(k.properDivisors.card : ℤ) ≤ V p n ∧ V p n ≤ 0 ∧ (1 < k → V p n < 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk hn htop hnear
    have hkmax : k ≤ p := by
      apply Nat.le_of_mul_le_mul_right (c := p) _ (by omega)
      rw [← pow_two]
      rcases hnear with h | h <;> omega
    obtain ⟨m,hm,hmtop,hshift,hpair⟩ :
        ∃ m : ℕ, 0 < m ∧ m ≤ p^2 ∧ (m=k*p+2 ∨ m+2=k*p) ∧
          ((n+1=k*p ∧ n-1=m) ∨ (n-1=k*p ∧ n+1=m)) := by
      rcases hnear with h | h
      · exact ⟨n+1, by omega, htop, Or.inl (by omega), Or.inr ⟨by omega,rfl⟩⟩
      · exact ⟨n-1, by omega, by omega, Or.inr (by omega), Or.inl ⟨h,rfl⟩⟩
    have hval : V p n = -(k.properDivisors.card : ℤ) -
        (if 2 ∣ k then V p (m/2) else 0) := by
      rw [val_recurrence p hn, unit_at_center (by omega : 2 ≤ p) hnear]
      rcases hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        rw [ha,hb,central_sum hp hk hkmax,translated_sum hp hm hmtop hshift] <;> omega
    by_cases heven : 2 ∣ k
    · rw [if_pos heven] at hval
      obtain ⟨j,hj⟩ := heven
      have hjpos : 0 < j := by omega
      have h2 : k*p = 2*(j*p) := by rw [hj]; ring
      have hjp : p ≤ j*p := by simpa using Nat.mul_le_mul_right p (show 1 ≤ j by omega)
      have near' : m/2 = j*p+1 ∨ m/2+1 = j*p := by
        rcases hshift with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have next := ih j (by omega) (m/2) hjpos
        (by rcases near' with h | h <;> omega) (by omega) near'
      have hcard := divisor_count_grows hjpos
      rw [← hj] at hcard
      omega
    · rw [if_neg heven] at hval
      refine ⟨by omega, by omega, ?_⟩
      intro hk2
      have hcard : 0 < k.properDivisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr hk2⟩
      omega

/-- Any composite neighbor with a prime divisor at least sqrt(n+1) excludes equality. -/
theorem large_prime_factor (n m p : ℕ) (hn : 2 < n) (hm : m=n-1 ∨ m=n+1)
    (hcomp : ¬ m.Prime) (hp : p.Prime) (hd : p ∣ m) (htop : n+1 ≤ p^2) :
    c n ≠ (n : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst p
    have h3 : n = 3 := by norm_num at htop; omega
    subst n
    decide +kernel
  · have hlarge : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    obtain ⟨k,he⟩ := hd
    have hmul : m = k*p := by simpa [Nat.mul_comm] using he
    have mpos : 0 < m := by rcases hm with h | h <;> omega
    have hk : 1 < k := by
      by_contra! hh
      by_cases h0 : k = 0
      · rw [h0, zero_mul] at hmul
        omega
      · rw [show k = 1 by omega, one_mul] at hmul
        exact hcomp (hmul ▸ hp)
    have hnear : n = k*p+1 ∨ n+1 = k*p := by rcases hm with h | h <;> omega
    have neg := (bounds p hlarge k n (by omega) (by omega) htop hnear).2.2 hk
    intro heq
    change padicValRat p (c n) < 0 at neg
    rw [heq, padicValRat.of_nat, unit_at_center hp.two_le hnear] at neg
    omega

end A277439

theorem OMA.solution : OMA.R_oeis_a277439_R1.H1 := A277439.large_prime_factor
