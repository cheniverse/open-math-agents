import OMAReductions.R_oeis_a162657_R1_H2_R2_H2_R1

/-!
# Two-prime denominators up to base 11

Credit: @cheniverse with GPT-6.3 Astra (Codex).
The small multipliers force any obstruction at 11 into a list
of 27 primes with a congruence on each exponent. The two remaining
finite steps will use the full congruence for four of those primes.
The excluded pair (2,3) belongs to the other branch of the parent.

Every arithmetic certificate is checked in the kernel. The prime lookup
tables are proved from 2 by the Lucas criterion. A certificate search
and its factorization software are not part of the trusted computation.
-/

/-!
# A162657 for denominators with one odd prime at least five

For every prime p ≥ 5 and all natural a, b, construct m with reduced
denominator 2^a * p^b for the rational number σ(m)/m.
This handles part of the two-prime branch of OEIS A162657.
-/

namespace A162657
open ArithmeticFunction

def Realized (n : ℕ) : Prop :=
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

private def S (p b : ℕ) := ∑ i ∈ Finset.range (b+1), p^i
private def M (a : ℕ) := 2^(a+1) - 1
private def UnitAt (p x : ℕ) := Nat.Coprime 2 x ∧ Nat.Coprime p x

private theorem oddM (a : ℕ) : Nat.Coprime 2 (M a) := by
  rw [Nat.prime_two.coprime_iff_not_dvd]
  rw [show M a = ∑ i ∈ Finset.range (a+1), 2^i by
    simp [M, Nat.geomSum_eq (show 2 ≤ 2 by decide)]]
  exact not_dvd_S 2 a Nat.prime_two

private theorem oddPart {p : ℕ} (hp : p.Prime) (b : ℕ) :
    ∃ t v : ℕ, S p b = 2^t*v ∧ UnitAt p v := by
  have hd : ¬ p ∣ S p b := not_dvd_S p b hp
  have hn : S p b ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  obtain ⟨t,v,hv,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by decide)
  rw [h] at hd
  exact ⟨t,v,h, Nat.prime_two.coprime_iff_not_dvd.mpr hv,
    (hp.coprime_iff_not_dvd.mpr hd).of_dvd_right (dvd_mul_left _ _)⟩

/-- The factors r, 2^(t+i), p^(k+j) cancel exactly in the abundancy index. -/
private theorem build {a b p t i k j r v w z : ℕ} (hp : p.Prime) (hl : 5 ≤ p)
    (hr : 0 < r) (hM : M (a+t+i) = p^k*w) (hS : S p (b+k+j) = 2^t*v)
    (hR : sigma 1 r = 2^i*p^j*z) (hw : UnitAt p w) (hv : UnitAt p v)
    (hz : UnitAt p z) (hd : r ∣ w*v) : Realized (2^a*p^b) := by
  have hc := (hw.1.mul_right hv.1)
  have hq := (hw.2.mul_right hv.2)
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have c1 := (c2p.pow_left (a+t+i)).pow_right (b+k+j)
  have c2 := ((hc.of_dvd_right hd).pow_left (a+t+i)).mul_left
    ((hq.of_dvd_right hd).pow_left (b+k+j))
  obtain ⟨u,hu⟩ := hd
  rw [hu] at hc hq
  have hdu := dvd_mul_left u r
  have hprim := (((hc.of_dvd_right hdu).mul_right hz.1).pow_left a).mul_left
    (((hq.of_dvd_right hdu).mul_right hz.2).pow_left b)
  let m := 2^(a+t+i)*p^(b+k+j)*r
  have pp := hp.pos
  have hmp : 0 < m := by unfold m; positivity
  refine ⟨m,hmp,den_of m _ (u*z) hmp (by positivity) ?_ hprim.symm⟩
  have h2 : sigma 1 (2^(a+t+i)) = p^k*w := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (show 2 ≤ 2 by decide)]
    simpa [M] using hM
  have h3 : sigma 1 (p^(b+k+j)) = 2^t*v := by
    rw [sigma_one_apply_prime_pow hp]
    exact hS
  unfold m
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime c1, h2, h3, hR]
  calc
    _ = (w*v) * (2^(a+t+i)*p^(b+k+j)) * z := by simp only [pow_add]; ring
    _ = _ := by rw [hu]; ring

private theorem shifted {p a i : ℕ} (h : p ∣ M a) (hi : ¬ p ∣ 2^i-1) :
    ¬ p ∣ M (a+i) := by
  have eq : M (a+i) = M a * 2^i + (2^i-1) := by
    unfold M
    rw [show a+i+1 = a+1+i by omega, pow_add, Nat.sub_mul, one_mul]
    have h1 : 1 ≤ 2^i := Nat.one_le_pow i 2 (by decide)
    have h2 : 1 ≤ 2^(a+1) := Nat.one_le_pow _ 2 (by decide)
    have := Nat.mul_le_mul_right (2^i) h2
    rw [one_mul] at this
    omega
  rw [eq, ← Nat.dvd_add_iff_right (h.mul_right _)]
  exact hi

private theorem aux {a b p t i r v z : ℕ} (hp : p.Prime) (hl : 5 ≤ p)
    (hS : S p b = 2^t*v) (hv : UnitAt p v)
    (hr : 0 < r) (hR : sigma 1 r = 2^i*z) (hz : UnitAt p z)
    (hc : ¬ p ∣ M (a+t+i)) (hd : r ∣ M (a+t+i)*v) : Realized (2^a*p^b) := by
  exact build (k:=0) (j:=0) (i:=i) (t:=t) (w:=M (a+t+i)) (v:=v) (z:=z)
    hp hl hr (by simp) (by simpa using hS) (by simpa using hR)
    ⟨oddM _,hp.coprime_iff_not_dvd.mpr hc⟩ hv hz hd

private theorem sigPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = 1+p := by
  simpa [Finset.sum_range_succ] using (sigma_one_apply_prime_pow (i:=1) hp)

private theorem sigPair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ≠ q) : sigma 1 (p*q) = (1+p)*(1+q) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr h),
    sigPrime hp,sigPrime hq]

private theorem Sstep (b d : ℕ) : S 7 (b+d) =
    S 7 b + 7^(b+1) * (∑ j ∈ Finset.range d, (7:ℕ)^j) := by
  unfold S
  rw [show b+d+1 = b+1+d by omega, Finset.sum_range_add, Finset.mul_sum]
  simp only [pow_add]

private theorem evenSeven {b : ℕ} (h : b%2=0) : UnitAt 7 (S 7 b) := by
  refine ⟨Nat.prime_two.coprime_iff_not_dvd.mpr ?_,
    (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
      (not_dvd_S 7 b (by decide))⟩
  rw [show b=2*(b/2) by omega]
  generalize b/2 = l
  induction l with
  | zero => simp [S]
  | succ l ih =>
    rw [Nat.mul_succ, Sstep, show (∑ j ∈ Finset.range 2, (7:ℕ)^j) = 8 by decide]
    omega

private theorem oneSeven {b : ℕ} (h : b%4=1) :
    ∃ v : ℕ, S 7 b = 2^3*v ∧ UnitAt 7 v := by
  have res : S 7 b % 16 = 8 := by
    rw [show b=4*(b/4)+1 by omega]
    generalize b/4 = l
    induction l with
    | zero => decide
    | succ l ih =>
      rw [show 4*(l+1)+1 = 4*l+1+4 by omega, Sstep,
        show (∑ j ∈ Finset.range 4, (7:ℕ)^j) = 400 by decide]
      omega
  have h7 : Nat.Coprime 7 (S 7 b) :=
    (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr (not_dvd_S 7 b (by decide))
  refine ⟨S 7 b/8, by omega, Nat.prime_two.coprime_iff_not_dvd.mpr (by omega),
    h7.of_dvd_right ?_⟩
  exact ⟨8,by omega⟩

private theorem fiveSeven {b : ℕ} (h : b%4=3) : 5 ∣ S 7 b := by
  rw [show b=4*(b/4)+3 by omega]
  generalize b/4 = l
  induction l with
  | zero => decide
  | succ l ih =>
    rw [show 4*(l+1)+3 = 4*l+3+4 by omega, Sstep,
      show (∑ j ∈ Finset.range 4, (7:ℕ)^j) = 400 by decide]
    omega

private theorem sevenOnce {a : ℕ} (h3 : 3 ∣ a+1) (h7 : ¬ 7 ∣ a+1) :
    ∃ w : ℕ, M a = 7^1*w ∧ UnitAt 7 w := by
  have h : 7 ∣ M a := Nat.pow_sub_one_dvd_pow_sub_one 2 h3
  obtain ⟨w,hw⟩ := h
  have hn : ¬ 49 ∣ M a := by
    intro hh
    have he := (Nat.modEq_iff_dvd' (n:=49) (show 1 ≤ 2^(a+1) from Nat.one_le_pow _ 2 (by decide))).mpr hh
    have prod : 1 ≡ 2^(a+1) [MOD 49] := he
    have h21 : 2^21 ≡ 1 [MOD 49] := by decide
    have hmod : 2^(a+1) ≡ 2^((a+1)%21) [MOD 49] := by
      calc
        _ = 2^((a+1)%21) * (2^21)^((a+1)/21) := by
          rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        _ ≡ 2^((a+1)%21) * 1^((a+1)/21) [MOD 49] :=
          (h21.pow _).mul_left _
        _ = _ := by simp
    have bad := prod.trans hmod
    have opts : (a+1)%21=3 ∨ (a+1)%21=6 ∨ (a+1)%21=9 ∨
        (a+1)%21=12 ∨ (a+1)%21=15 ∨ (a+1)%21=18 := by omega
    rcases opts with e|e|e|e|e|e <;> rw [e] at bad <;> revert bad <;> decide
  have ho := oddM a
  rw [hw] at hn ho
  refine ⟨w,by simpa using hw,ho.of_dvd_right (dvd_mul_left _ _),
    (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr ?_⟩
  intro hd
  exact hn (mul_dvd_mul (dvd_refl 7) hd)

private theorem orderSeven {a : ℕ} (h : 7 ∣ M a) : 3 ∣ a+1 := by
  have e := (Nat.modEq_iff_dvd' (n:=7)
    (show 1 ≤ 2^(a+1) from Nat.one_le_pow _ 2 (by decide))).mpr h
  have c : 2^3 ≡ 1 [MOD 7] := by decide
  have eq : 2^(a+1) ≡ 2^((a+1)%3) [MOD 7] := by
    calc
      _ = 2^((a+1)%3) * (2^3)^((a+1)/3) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2^((a+1)%3) * 1^((a+1)/3) [MOD 7] := (c.pow _).mul_left _
      _ = _ := by simp
  have bad := e.trans eq
  by_contra hh
  have opts : (a+1)%3=1 ∨ (a+1)%3=2 := by omega
  rcases opts with z|z <;> rw [z] at bad <;> revert bad <;> decide

private theorem evenExponent {a b : ℕ} (hb : b%2=0) (hm : 12 ∣ a+3+1) :
    Realized (2^a*7^b) := by
  have hp : Nat.Prime 7 := by decide
  have hn : M (a+3) ≠ 0 := fun h => Nat.prime_two.coprime_iff_not_dvd.mp
    (oddM _) (h ▸ dvd_zero _)
  obtain ⟨k,w,hw,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 7 (by decide)
  have hu : UnitAt 7 w := ⟨(oddM (a+3)).of_dvd_right (by rw [he]; exact dvd_mul_left _ _),
    hp.coprime_iff_not_dvd.mpr hw⟩
  have hd : 4095 ∣ M (a+3) := Nat.pow_sub_one_dvd_pow_sub_one 2 hm
  rw [he] at hd
  by_cases hk : k%2=0
  · have hr := ((show Nat.Coprime 15 7 by decide).pow_right k).dvd_of_dvd_mul_left
      ((show 15 ∣ 4095 by decide).trans hd)
    refine build (r:=15) (i:=3) (t:=0) (k:=k) (j:=0) (v:=S 7 (b+k+0))
      (w:=w) (z:=3) hp (by decide) (by decide) he (by simp) ?_ hu
      (evenSeven (by omega)) (by unfold UnitAt; decide) (hr.mul_right _)
    exact sigPair (p:=3) (q:=5) (by decide) (by decide) (by decide)
  · have hr := ((show Nat.Coprime 39 7 by decide).pow_right k).dvd_of_dvd_mul_left
      ((show 39 ∣ 4095 by decide).trans hd)
    refine build (r:=39) (i:=3) (t:=0) (k:=k) (j:=1) (v:=S 7 (b+k+1))
      (w:=w) (z:=1) hp (by decide) (by decide) he (by simp) ?_ hu
      (evenSeven (by omega)) (by unfold UnitAt; decide) (hr.mul_right _)
    exact sigPair (p:=3) (q:=13) (by decide) (by decide) (by decide)

/-- Only the shift by three can preserve a prime divisor p ≥ 5, and then p = 7. -/
private theorem exceptional {a b t v : ℕ} (hs : S 7 b = 2^t*v) (hv : UnitAt 7 v)
    (hm : 7 ∣ M (a+t)) (hc : (a+t)%4=0) : Realized (2^a*7^b) := by
  have hp : Nat.Prime 7 := by decide
  have h3 := orderSeven hm
  by_cases he : b%2=0
  · have ht : t=0 := by
      by_contra h
      have hd : 2 ∣ S 7 b := by
        rw [hs]
        exact (dvd_pow_self 2 h).mul_right _
      exact Nat.prime_two.coprime_iff_not_dvd.mp (evenSeven he).1 hd
    exact evenExponent he (by omega)
  by_cases h5 : b%4=3
  · have h := fiveSeven h5
    rw [hs] at h
    have hd := ((show Nat.Coprime 5 2 by decide).pow_right t).dvd_of_dvd_mul_left h
    exact aux (i:=1) (r:=5) (z:=3) hp (by decide) hs hv (by decide)
      (sigPrime (p:=5) (by decide)) (by unfold UnitAt; decide)
      (shifted hm (by decide)) (hd.mul_left _)
  obtain ⟨u,hu,hunit⟩ := oneSeven (b:=b) (by omega)
  have ht : t=3 := by
    have hu2 := Nat.prime_two.coprime_iff_not_dvd.mp hunit.1
    have hv2 := Nat.prime_two.coprime_iff_not_dvd.mp hv.1
    by_cases ht : 4 ≤ t
    · have hd := (Nat.pow_dvd_pow 2 ht).mul_right v
      rw [← hs,hu] at hd
      omega
    interval_cases t <;> norm_num at hs <;> omega
  subst t
  by_cases h7 : 7 ∣ a+1
  · have hd : 3*43*127 ∣ M (a+3+11) :=
      (show 3*43*127 ∣ 2^14-1 by decide).trans
        (Nat.pow_sub_one_dvd_pow_sub_one 2 (by omega))
    have hw : sigma 1 (3*43*127) = 2^11*11 := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3*43) 127 by decide),
        sigPair (p:=3) (q:=43) (by decide) (by decide) (by decide),
        sigPrime (p:=127) (by decide)]
      decide
    exact aux (r:=3*43*127) (i:=11) (z:=11) hp (by decide) hu hunit (by decide) hw
      (by unfold UnitAt; decide) (shifted hm (by decide)) (hd.mul_right _)
  · obtain ⟨w,hw,hwc⟩ := sevenOnce (a:=a) (by omega) h7
    exact build (r:=1) (i:=0) (t:=0) (k:=1) (j:=0) (w:=w) (v:=S 7 (b+1)) (z:=1)
      hp (by decide) (by decide) hw (by simp)
      (isMultiplicative_sigma (k:=1)).map_one
      hwc (evenSeven (by omega)) (by unfold UnitAt; decide) (one_dvd _)

/-- Every 2^a p^b with prime p ≥ 5 is a reduced denominator of σ(m)/m. -/
theorem two_prime (a b p : ℕ) (hp : p.Prime) (hl : 5 ≤ p) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 2^a*p^b := by
  change Realized (2^a*p^b)
  obtain ⟨t,v,hs,hv⟩ := oddPart hp b
  have u1 : UnitAt p 1 := ⟨by decide, Nat.coprime_one_right p⟩
  have n3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have u3 : UnitAt p 3 := ⟨by decide,hp.coprime_iff_not_dvd.mpr n3⟩
  by_cases hm : p ∣ M (a+t)
  · by_cases h2 : 2 ∣ a+t+1
    · have hd : 3 ∣ M (a+t+2) := Nat.pow_sub_one_dvd_pow_sub_one 2
        (show 2 ∣ a+t+2+1 by omega)
      exact aux (r:=3) (i:=2) (z:=1) hp hl hs hv (by decide)
        (sigPrime (p:=3) (by decide)) u1 (shifted hm n3) (hd.mul_right _)
    by_cases h4 : 4 ∣ a+t+1+1
    · have hd : 5 ∣ M (a+t+1) := (show 5 ∣ 2^4-1 by decide).trans
        (Nat.pow_sub_one_dvd_pow_sub_one 2 h4)
      exact aux (r:=5) (i:=1) (z:=3) hp hl hs hv (by decide)
        (sigPrime (p:=5) (by decide)) u3 (shifted hm (by norm_num; omega)) (hd.mul_right _)
    by_cases h7 : p ∣ 7
    · have ep := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7
      subst p
      exact exceptional hs hv hm (by omega)
    have hd : 15 ∣ M (a+t+3) := Nat.pow_sub_one_dvd_pow_sub_one 2
      (show 4 ∣ a+t+3+1 by omega)
    exact aux (r:=15) (i:=3) (z:=3) hp hl hs hv (by decide)
      (sigPair (p:=3) (q:=5) (by decide) (by decide) (by decide))
      u3 (shifted hm h7) (hd.mul_right _)
  · exact aux (r:=1) (i:=0) (z:=1) hp hl hs hv (by decide)
      (isMultiplicative_sigma (k:=1)).map_one u1 hm (one_dvd _)

end A162657

/-!
# Canceling auxiliary factors in A162657

A multiplier Z supplied by the divisor sum of q^b can be used uniformly
for all exponents a, b where p divides that sum. The construction can
also draw factors from the adjusted p-part, subject to the same check.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
The starting valuation test was also described in @Value-DD's note #447619.
-/

namespace A162657
open Finset ArithmeticFunction

theorem geom_block (q x y : ℕ) :
    ∑ i ∈ range (x+y), q^i =
      (∑ i ∈ range x, q^i) + q^x * ∑ i ∈ range y, q^i := by
  rw [sum_range_add, Finset.mul_sum]
  simp only [pow_add]

theorem geom_multiple {q x y : ℕ} (h : x ∣ y) :
    (∑ i ∈ range x, q^i) ∣ ∑ i ∈ range y, q^i := by
  obtain ⟨t,rfl⟩ := h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,geom_block]
    exact dvd_add ih (dvd_mul_left _ _)

theorem period_divisor {p q d n : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hpp : p ∣ (q^d-1)/(q-1))
    (hsmall : ∀ j : Fin d, j.val ≠ 0 → ¬p ∣ (q^j.val-1)/(q-1))
    (hn : p ∣ ∑ i ∈ range n, q^i) : d ∣ n := by
  have hdv : p ∣ ∑ i ∈ range d, q^i := by rw [Nat.geomSum_eq hq.two_le]; exact hpp
  have hv := hdv.trans (geom_multiple (dvd_mul_right d (n/d)))
  apply Nat.dvd_of_mod_eq_zero
  by_contra he
  apply hsmall ⟨n%d,Nat.mod_lt _ hd⟩ he
  change p ∣ (q^(n%d)-1)/(q-1)
  rw [← Nat.geomSum_eq hq.two_le]
  have hsum : p ∣ ∑ i ∈ range (n%d+d*(n/d)), q^i := by rw [Nat.mod_add_div]; exact hn
  rw [geom_block] at hsum
  exact (Nat.dvd_add_left (hv.mul_left _)).mp hsum

/-- The numerator may pay for Z from either prime or from the other factors of Z. -/
theorem pay_aux {p q a b t Z u : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hz : 0 < Z) (cz : Nat.Coprime (p*q) Z)
    (he : (∑ i ∈ range (b+1), q^i) * sigma 1 Z = p^t*u)
    (hu : Nat.Coprime (p*q) u)
    (hnew : ¬ q ∣ ∑ i ∈ range (a+t+1), p^i)
    (paid : Z ∣ (∑ i ∈ range (a+t+1), p^i) * u) : Realized (p^a*q^b) := by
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
    (hnew : ¬ q ∣ ∑ i ∈ range (a+t+1),p^i) : Realized (p^a*q^b) := by
  apply pay_aux (Z:=1) (t:=t) hp hq hne (by decide) (Nat.coprime_one_right _) _ hv hnew
    (one_dvd _)
  rw [isMultiplicative_sigma.map_one, mul_one, he]

theorem rescue {p q a b Z s w : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hz : 0 < Z) (cz : Nat.Coprime (p*q) Z)
    (weight : sigma 1 Z = p^s*w) (cw : Nat.Coprime (p*q) w)
    (hs : ¬ q ∣ ∑ i ∈ range s,p^i)
    (paid : Z ∣ (∑ i ∈ range (b+1),q^i) * sigma 1 Z) :
    Realized (p^a*q^b) := by
  have hq0 := not_dvd_S q b hq
  have hn : (∑ i ∈ range (b+1),q^i) ≠ 0 := fun h => hq0 (h ▸ dvd_zero _)
  obtain ⟨t,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  rw [he] at hq0
  have cv := (hp.coprime_iff_not_dvd.mpr hv).mul_left
    ((hq.coprime_iff_not_dvd.mpr hq0).of_dvd_right (dvd_mul_left v (p^t)))
  by_cases h : q ∣ ∑ i ∈ range (a+t+1),p^i
  · have he' : (∑ i ∈ range (b+1), q^i) * sigma 1 Z = p^(t+s)*(v*w) := by
      rw [he,weight,pow_add]; ring
    rw [he'] at paid
    have hh := ((Nat.coprime_mul_iff_left.mp cz).1.symm.pow_right (t+s)).dvd_of_dvd_mul_left paid
    exact pay_aux (t:=t+s) hp hq hne hz cz he' (cv.mul_right cw)
      (by rw [← add_assoc a t s]; exact break_cross h hs) (hh.mul_left _)
  exact compensate hp hq hne cv he h

theorem certify_direction {p q d s Z W : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (weight : sigma 1 Z = W)
    (cert : 0 < d ∧ p ∣ (q^d-1)/(q-1) ∧
      (∀ j : Fin d, j.val ≠ 0 → ¬ p ∣ (q^j.val-1)/(q-1)) ∧
      0 < Z ∧ Nat.Coprime (p*q) Z ∧ p^s ∣ W ∧ Nat.Coprime (p*q) (W/p^s) ∧
      ¬ q ∣ (p^s-1)/(p-1) ∧ Z ∣ (q^d-1)/(q-1)*W) :
    ∀ a b : ℕ, p ∣ (∑ i ∈ range (b+1),q^i) → Realized (p^a*q^b) := by
  obtain ⟨hd,hp0,hsmall,hz,hc,hw,hv,hq0,hpay⟩ := cert
  intro a b h
  have hh := period_divisor hq hd hp0 hsmall h
  refine rescue (s:=s) (Z:=Z) (w:=W/p^s) hp hq hne hz hc ?_ hv ?_ ?_
  · rw [weight, Nat.mul_div_cancel' hw]
  · rwa [Nat.geomSum_eq hp.two_le]
  · rw [weight]
    rw [← Nat.geomSum_eq hq.two_le] at hpay
    exact hpay.trans (mul_dvd_mul (geom_multiple (q:=q) hh) (dvd_refl W))

theorem two_directions {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (forward : ∀ a b : ℕ, p ∣ (∑ i ∈ range (b+1),q^i) → Realized (p^a*q^b))
    (backward : ∀ b a : ℕ, q ∣ (∑ i ∈ range (a+1),p^i) → Realized (q^b*p^a))
    (a b : ℕ) : Realized (p^a*q^b) := by
  by_cases h : p ∣ (∑ i ∈ range (b+1),q^i)
  · exact forward a b h
  by_cases j : q ∣ (∑ i ∈ range (a+1),p^i)
  · rw [mul_comm]
    exact backward b a j
  exact compensate (t:=0) hp hq hne ((hp.coprime_iff_not_dvd.mpr h).mul_left
    (hq.coprime_iff_not_dvd.mpr (not_dvd_S q b hq))) (by simp) j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78bdd3a49ef377d09f6757d5b250831fd847fc37/reductions/oeis-a162657.R1.H2.R2.lean#L84-L97 (via LTS Wiki)
-- Credit: @ordinarybob for the prime-power factorization lemma.
theorem factor_weight (terms : List (ℕ × ℕ))
    (primes : ∀ t ∈ terms, t.1.Prime)
    (separate : (terms.map (fun t => t.1^t.2)).Pairwise Nat.Coprime) :
    ArithmeticFunction.sigma 1 (terms.map (fun t => t.1^t.2)).prod =
      (terms.map (fun t => (t.1^(t.2+1)-1)/(t.1-1))).prod := by
  induction terms with
  | nil => exact ArithmeticFunction.isMultiplicative_sigma.map_one
  | cons term rest ih =>
    have hp := primes term (by simp)
    have hsep := List.pairwise_cons.mp separate
    have hind := ih (fun t ht => primes t (List.mem_cons_of_mem _ ht)) hsep.2
    simp only [List.map_cons,List.prod_cons]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_list_prod_right_iff.mpr hsep.1),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,Nat.geomSum_eq hp.two_le,hind]

/-- A finite list of prime powers suffices to certify all exponents in one direction. -/
theorem supply {p q d s : ℕ} (terms : List (ℕ × ℕ))
    (primes : ∀ t ∈ terms, t.1.Prime)
    (cert : let Z := (terms.map (fun t => t.1^t.2)).prod
            let W := (terms.map (fun t => (t.1^(t.2+1)-1)/(t.1-1))).prod
            (terms.map (fun t => t.1^t.2)).Pairwise Nat.Coprime ∧
            p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < d ∧ p ∣ (q^d-1)/(q-1) ∧
            (∀ j : Fin d, j.val ≠ 0 → ¬ p ∣ (q^j.val-1)/(q-1)) ∧
            0 < Z ∧ Nat.Coprime (p*q) Z ∧ p^s ∣ W ∧ Nat.Coprime (p*q) (W/p^s) ∧
            ¬ q ∣ (p^s-1)/(p-1) ∧ Z ∣ (q^d-1)/(q-1)*W) :
    ∀ a b : ℕ, p ∣ (∑ i ∈ range (b+1),q^i) → Realized (p^a*q^b) := by
  obtain ⟨sep,hp,hq,hne,rest⟩ := cert
  exact certify_direction (d:=d) (s:=s) hp hq hne (factor_weight terms primes sep) rest

end A162657

/-!
# Prime certificates for four-prime covers

The arithmetic is reduced to natural number computations in the Lean kernel.
A Lucas certificate lists the distinct prime divisors of n - 1. A divisibility
check with a power of their product permits the multiplicities to be omitted.
The test works with any finite list of previously verified primes.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Quads.Pratt

def modPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % p
  | k+1, e =>
    if e = 0 then 1 % p else
    let r := modPow p a k (e/2)
    (a^(e%2)*(r*r)) % p

theorem modPow_eq (p a k e : ℕ) : modPow p a k e = a^e % p := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [modPow]
    split_ifs with he
    · simp [he]
    dsimp only
    rw [ih]
    have h := (Nat.ModEq.refl (n:=p) (a^(e%2))).mul
      ((Nat.mod_modEq (a^(e/2)) p).mul (Nat.mod_modEq (a^(e/2)) p))
    rw [← pow_add,← pow_add,show e%2+(e/2+e/2) = e by omega] at h
    exact h

theorem cast_iff (p a e : ℕ) (hp : 1 < p) :
    (a : ZMod p)^e = 1 ↔ modPow p a 224 e = 1 := by
  rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff,modPow_eq]
  change a^e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

theorem member {q : ℕ} (hq : q.Prime) (v : List ℕ) (hv : ∀ x ∈ v, Nat.Prime x)
    (hd : q ∣ v.prod) : q ∈ v := by
  induction v with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hv _ List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun y hy => hv y (List.mem_cons_of_mem x hy)) h))

structure Entry where
  p : ℕ
  a : ℕ
  v : List ℕ

def Entry.Valid (base : List ℕ) (e : Entry) : Prop :=
  1 < e.p ∧ e.p-1 ∣ e.v.prod^224 ∧ modPow e.p e.a 224 (e.p-1) = 1 ∧
  ∀ q ∈ e.v, q ∈ base ∧ modPow e.p e.a 224 ((e.p-1)/q) ≠ 1

instance (base : List ℕ) (e : Entry) : Decidable (e.Valid base) := by
  unfold Entry.Valid
  infer_instance

theorem entry_prime (base : List ℕ) (hb : ∀ q ∈ base, Nat.Prime q) (e : Entry)
    (ok : e.Valid base) : e.p.Prime := by
  obtain ⟨hp,hd,ha,hv⟩ := ok
  apply lucas_primality e.p e.a ((cast_iff _ _ _ hp).mpr ha)
  intro q hq hdiv h
  have hm : q ∈ e.v := member hq _ (fun x hx => hb x (hv x hx).1)
    (hq.dvd_of_dvd_pow (hdiv.trans hd))
  exact (hv _ hm).2 ((cast_iff _ _ _ hp).mp h)

def extend (base : List ℕ) : List Entry → List ℕ
  | [] => base
  | e :: more =>
    if e.Valid base then extend (e.p :: base) more else []

theorem extend_prime (base : List ℕ) (hb : ∀ q ∈ base, Nat.Prime q) (es : List Entry) :
    ∀ q ∈ extend base es, Nat.Prime q := by
  induction es generalizing base with
  | nil => exact hb
  | cons e more ih =>
    rw [extend]
    split_ifs with ok
    · apply ih
      intro q hq
      rcases List.mem_cons.mp hq with h|h
      · exact h.symm ▸ entry_prime base hb e ok
      exact hb q h
    simp

end A162657.Quads.Pratt

/-!
# A necessary condition for a counterexample with two prime factors

Any failure gives one integer X at which all applicable multipliers
have the same exceptional prime. The exponent of q is unrestricted.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
This formalizes the multiplier principle of @renatocastro33 in
Left to Solve notes #1449999 and #1451541 on A162657.
-/

namespace A162657.Pair
open Finset ArithmeticFunction

/-- E contains all primes at which the indicated shift might fail. -/
def Shift (p g s E : ℕ) : Prop :=
  ∃ Z W : ℕ, 0 < Z ∧ Nat.Coprime p Z ∧ sigma 1 Z = p^s*W ∧ Nat.Coprime p W ∧
    Z ∣ (∑ i ∈ range g,p^i)*sigma 1 Z ∧ Z*W*(∑ i ∈ range s,p^i) ∣ E

theorem certify {p g s E : ℕ} (l : List (ℕ × ℕ)) (pr : ∀ t ∈ l, t.1.Prime)
    (ok : let Z := (l.map (fun t => t.1^t.2)).prod
          let W := (l.map (fun t => (t.1^(t.2+1)-1)/(t.1-1))).prod
          (l.map (fun t => t.1^t.2)).Pairwise Nat.Coprime ∧ p.Prime ∧
          0 < Z ∧ Nat.Coprime p Z ∧ p^s ∣ W ∧ Nat.Coprime p (W/p^s) ∧
          Z ∣ (p^g-1)/(p-1)*W ∧ Z*(W/p^s)*((p^s-1)/(p-1)) ∣ E) :
    Shift p g s E := by
  let Z := (l.map (fun t => t.1^t.2)).prod
  let W := (l.map (fun t => (t.1^(t.2+1)-1)/(t.1-1))).prod
  obtain ⟨sep,hp,hz,cz,hd,cw,hpay,hbad⟩ := ok
  have hw : sigma 1 Z = W := factor_weight l pr sep
  refine ⟨Z,W/p^s,hz,cz,hw.trans (Nat.mul_div_cancel' hd).symm,cw,?_,?_⟩
  · rwa [hw,Nat.geomSum_eq hp.two_le]
  · rwa [Nat.geomSum_eq hp.two_le]

def Blocked (p q X : ℕ) : Prop :=
  ∀ {g s E : ℕ}, Shift p g s E → g ∣ X+s → q ∣ E

theorem obstruction {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (bad : ¬Realized (p^a*q^b)) :
    ∃ t : ℕ, q ∣ (∑ i ∈ range (a+t+1),p^i) ∧ Blocked p q (a+t+1) ∧
      (0 < t → p ∣ ∑ i ∈ range (b+1),q^i) := by
  have hq0 := not_dvd_S q b hq
  have hn : (∑ i ∈ range (b+1), q^i) ≠ 0 := fun h => hq0 (h ▸ dvd_zero _)
  obtain ⟨t,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  rw [he] at hq0
  have cv := (hp.coprime_iff_not_dvd.mpr hv).mul_left
    ((hq.coprime_iff_not_dvd.mpr hq0).of_dvd_right (dvd_mul_left v (p^t)))
  have h : q ∣ (∑ i ∈ range (a+t+1),p^i) :=
    of_not_not (fun hh => bad (compensate hp hq hne cv he hh))
  refine ⟨t,h,?_,?_⟩
  · intro g s E rule hd
    obtain ⟨Z,W,hz,cpz,wt,cpw,paid,fac⟩ := rule
    by_contra ne
    have c := (hq.coprime_iff_not_dvd.mpr ne).of_dvd_right fac
    obtain ⟨czw,cs⟩ := Nat.coprime_mul_iff_right.mp c
    obtain ⟨cz,cw⟩ := Nat.coprime_mul_iff_right.mp czw
    have haux : Z ∣ (∑ i ∈ range (a+t+s+1),p^i)*sigma 1 Z := by
      have d : g ∣ a+t+s+1 := by rwa [add_right_comm (a+t) s 1]
      exact paid.trans (mul_dvd_mul (geom_multiple d) (dvd_refl _))
    rw [wt,mul_left_comm] at haux
    have hpay := (cpz.symm.pow_right s).dvd_of_dvd_mul_left haux
    apply bad
    refine pay_aux (Z:=Z) (t:=t+s) (u:=v*W) hp hq hne hz (cpz.mul_left cz)
      ?_ (cv.mul_right (cpw.mul_left cw)) ?_ ?_
    · rw [he,wt,pow_add]; ac_rfl
    · rw [← add_assoc a t s]
      exact break_cross h (hq.coprime_iff_not_dvd.mp cs)
    · rw [← add_assoc a t s,← mul_assoc,mul_right_comm]
      exact hpay.mul_right _
  · intro ht
    rw [he]
    exact (dvd_pow_self _ ht.ne').mul_right _

theorem common {q v : ℕ} (hq : q.Prime) (hd : q ∣ v)
    (ls : List ℕ) (hp : ∀ t ∈ ls, t.Prime)
    (pr : v ∣ ls.prod^1024) : q ∈ ls := by
  have dv := hq.dvd_of_dvd_pow (hd.trans pr)
  clear pr hd
  induction ls with
  | nil => exact (hq.not_dvd_one dv).elim
  | cons r rs ih =>
    rw [List.prod_cons] at dv
    rcases hq.dvd_mul.mp dv with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp r List.mem_cons_self)).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun t ht => hp t (List.mem_cons_of_mem _ ht)) h)

end A162657.Pair

/-!
# Checking a large table of primes in short runs

A Lucas certificate refers to factors of p-1 by their indices in
the table. These indices must be smaller than the current one.
Each run extends the proved prefix. There is no primality oracle.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.CheckedPrimes
open Quads.Pratt

structure Test where
  w : ℕ
  refs : List ℕ

def Test.Valid (a : ℕ → ℕ) (i : ℕ) (e : Test) : Prop :=
  1 < a i ∧ a i - 1 ∣ (e.refs.map a).prod ^ 384 ∧
  modPow (a i) e.w 384 (a i - 1) = 1 ∧
  ∀ j ∈ e.refs, j < i ∧ modPow (a i) e.w 384 ((a i - 1) / a j) ≠ 1

instance (a : ℕ → ℕ) (i : ℕ) (e : Test) : Decidable (e.Valid a i) := by
  unfold Test.Valid; infer_instance

def Prefix (a : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, (a i).Prime

theorem lift_one {a : ℕ → ℕ} {i : ℕ} {e : Test}
    (prev : Prefix a i) (h : e.Valid a i) : Prefix a (i+1) := by
  intro j hj
  by_cases eq : j = i
  swap
  · exact prev j (by omega)
  subst j
  obtain ⟨hp,hd,hw,hv⟩ := h
  have cast (n : ℕ) : (e.w : ZMod (a i))^n = 1 ↔ modPow (a i) e.w 384 n = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod (a i)),ZMod.natCast_eq_natCast_iff,modPow_eq]
    change e.w^n % a i = 1 % a i ↔ _
    rw [Nat.mod_eq_of_lt hp]
  apply lucas_primality (a i) e.w ((cast _).mpr hw)
  intro r hr dr he
  have pr : ∀ p ∈ e.refs.map a, Nat.Prime p := by
    intro p h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact prev t (hv _ ht).1
  have hm := member hr _ pr (hr.dvd_of_dvd_pow (dr.trans hd))
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  exact (hv t ht).2 ((cast _).mp he)

def run (a : ℕ → ℕ) : ℕ → List Test → Bool
  | _, [] => true
  | i, e::es => decide (e.Valid a i) && run a (i+1) es

theorem extend_run {a : ℕ → ℕ} {k : ℕ} (prev : Prefix a k)
    (v : List Test) (ok : run a k v = true) : Prefix a (k+v.length) := by
  induction v generalizing k with
  | nil => exact prev
  | cons e v ih =>
    rw [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.length_cons,show k+(v.length+1) = k+1+v.length by omega]
    exact ih (lift_one prev ok.1) ok.2

end A162657.CheckedPrimes

/-!
# All two-prime targets with a prime at most seven

The exceptional-prime intersection argument follows @renatocastro33
(Left to Solve notes #1449998 and #1449999). The selected multipliers
come from Achim Flammenkamp's list of multiply perfect numbers,
https://wwwhomes.uni-bielefeld.de/achim/mpn.html. We recheck every
integer identity and every prime needed for the proof.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Pair
open Finset

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
   43, 47, 53, 61, 71, 73, 79, 83, 89, 97, 107, 127, 137,
   151, 157, 191, 197, 257, 271, 281, 283, 313, 331, 337, 367, 379,
   487, 521, 547, 683, 757, 911, 1093, 1289, 1493, 1801, 2003, 2203, 3851]

set_option maxHeartbeats 5000000 in
private theorem primes_ok : ∀ p ∈ smallPrimes, Nat.Prime p := by
  simp only [smallPrimes,List.forall_mem_cons]
  norm_num

private def entries : List Quads.Pratt.Entry :=
  [⟨5419, 3, [2, 3, 7, 43]⟩,
   ⟨5659, 2, [2, 3, 23, 41]⟩,
   ⟨11317, 2, [2, 3, 23, 41]⟩,
   ⟨13627, 2, [2, 3, 757]⟩,
   ⟨30841, 7, [2, 3, 5, 257]⟩,
   ⟨30941, 2, [2, 5, 7, 13, 17]⟩,
   ⟨61681, 29, [2, 3, 5, 257]⟩,
   ⟨92737, 5, [2, 3, 7, 23]⟩,
   ⟨178481, 3, [2, 5, 23, 97]⟩,
   ⟨484727, 5, [2, 11, 2003]⟩,
   ⟨649657, 5, [2, 3, 7, 1289]⟩,
   ⟨2796203, 5, [2, 23, 89, 683]⟩,
   ⟨2908363, 2, [2, 3, 484727]⟩,
   ⟨2413941289, 34, [2, 3, 11, 61, 13627]⟩]

private def table : List ℕ := Quads.Pratt.extend smallPrimes entries

private theorem table_ok : ∀ p ∈ table, Nat.Prime p :=
  Quads.Pratt.extend_prime smallPrimes primes_ok entries

private def risk0 : ℕ := 2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift0 : Shift 3 2 1 risk0 := by
  let l : List (ℕ × ℕ) :=
    [(2,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk0; decide +kernel)

private def risk1 : ℕ := 288

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift1 : Shift 5 2 1 risk1 := by
  let l : List (ℕ × ℕ) :=
    [(2,3), (3,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk1; decide +kernel)

private def risk2 : ℕ := 4

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift2 : Shift 7 2 1 risk2 := by
  let l : List (ℕ × ℕ) :=
    [(2,2)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk2; decide +kernel)

private def risk3 : ℕ := 7008768

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift3 : Shift 7 4 2 risk3 := by
  let l : List (ℕ × ℕ) :=
    [(2,5), (3,2), (13,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk3; decide +kernel)

private def risk4 : ℕ := 1600

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift4 : Shift 3 2 2 risk4 := by
  let l : List (ℕ × ℕ) :=
    [(2,3), (5,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk4; decide +kernel)

private def risk5 : ℕ := 50176

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift5 : Shift 3 2 2 risk5 := by
  let l : List (ℕ × ℕ) :=
    [(2,5), (7,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk5; decide +kernel)

private def risk6 : ℕ := 8045663084932644864

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift6 : Shift 5 2 2 risk6 := by
  let l : List (ℕ × ℕ) :=
    [(2,7), (3,4), (7,1), (11,2), (17,1), (19,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk6; decide +kernel)

private def risk7 : ℕ := 40955892634174242816

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift7 : Shift 5 2 2 risk7 := by
  let l : List (ℕ × ℕ) :=
    [(2,7), (3,5), (7,2), (13,1), (17,1), (19,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk7; decide +kernel)

private def risk8 : ℕ := 21924428458209557013432631296

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift8 : Shift 5 2 2 risk8 := by
  let l : List (ℕ × ℕ) :=
    [(2,11), (3,5), (7,2), (13,2), (19,1), (31,1),
     (61,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk8; decide +kernel)

private def risk9 : ℕ := 1806540076109349791058701284540416

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift9 : Shift 5 2 2 risk9 := by
  let l : List (ℕ × ℕ) :=
    [(2,15), (3,7), (7,1), (11,1), (17,1), (41,1),
     (43,1), (257,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk9; decide +kernel)

private def risk10 : ℕ := 860454997373271290371333503667285297828609079433653157454117252042218157145634781374934440213578039977148971785545318400000000000000

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift10 : Shift 7 4 4 risk10 := by
  let l : List (ℕ × ℕ) :=
    [(2,39), (3,11), (5,7), (11,1), (13,2), (17,1),
     (19,2), (29,1), (31,2), (37,1), (41,1), (61,1),
     (73,1), (79,1), (83,1), (127,1), (157,1), (313,1),
     (331,1), (2203,1), (30841,1), (61681,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk10; decide +kernel)

private def risk11 : ℕ := 19324633829460157759829258790325069682662908390137137531052862281087752403727943628721322543242250034455084644991218074207348538609135782871619199703541364527200758375487897600000000

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift11 : Shift 7 4 4 risk11 := by
  let l : List (ℕ × ℕ) :=
    [(2,45), (3,17), (5,4), (11,3), (13,2), (17,1),
     (19,4), (23,1), (37,1), (43,1), (47,1), (61,2),
     (71,1), (97,1), (137,1), (151,2), (197,1), (271,1),
     (379,1), (547,1), (757,1), (911,1), (1093,1), (5419,1),
     (178481,1), (2796203,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk11; decide +kernel)

private def risk12 : ℕ := 29602733617532405417376076190996472695093325994267626146908704180609915821226997507040172147367272877302357947133755538926561167924506413540468213952453468908956160239468677280065821427600465300624179734212712588737573658332174766618892662506289054237121896085178153736708509317007000099046293504000000000000000000

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem shift12 : Shift 7 4 4 risk12 := by
  let l : List (ℕ × ℕ) :=
    [(2,62), (3,32), (5,9), (11,1), (13,4), (17,1),
     (23,3), (29,1), (31,2), (47,1), (53,3), (71,1),
     (73,2), (83,3), (89,1), (107,1), (127,1), (191,1),
     (281,1), (283,2), (331,1), (337,1), (367,1), (487,2),
     (521,2), (1493,1), (1801,1), (3851,1), (5659,1), (11317,1),
     (30941,1), (92737,1), (649657,1), (2908363,1), (2413941289,1)]
  exact certify l (fun t ht => table_ok t.1
    ((show ∀ r ∈ l, r.1 ∈ table by unfold l; decide +kernel) t ht))
    (by unfold l risk12; decide +kernel)

set_option maxRecDepth 40000 in
private theorem block3_2_1 {q X : ℕ} (hq : q.Prime) (hb : Blocked 3 q X)
    (hg : 2 ∣ X+1) : q ∈ [2] := by
  have hh0 := hb shift0 hg
  exact common hq hh0 _ (by simp only [List.forall_mem_cons]; norm_num)
    (by decide +kernel)

set_option maxRecDepth 40000 in
private theorem block5_2_1 {q X : ℕ} (hq : q.Prime) (hb : Blocked 5 q X)
    (hg : 2 ∣ X+1) : q ∈ [2, 3] := by
  have hh1 := hb shift1 hg
  exact common hq hh1 _ (by simp only [List.forall_mem_cons]; norm_num)
    (by decide +kernel)

set_option maxRecDepth 40000 in
private theorem block7_2_1 {q X : ℕ} (hq : q.Prime) (hb : Blocked 7 q X)
    (hg : 2 ∣ X+1) : q ∈ [2] := by
  have hh2 := hb shift2 hg
  exact common hq hh2 _ (by simp only [List.forall_mem_cons]; norm_num)
    (by decide +kernel)

set_option maxRecDepth 40000 in
private theorem block7_4_2 {q X : ℕ} (hq : q.Prime) (hb : Blocked 7 q X)
    (hg : 4 ∣ X+2) : q ∈ [2, 3, 13] := by
  have hh3 := hb shift3 hg
  exact common hq hh3 _ (by simp only [List.forall_mem_cons]; norm_num)
    (by decide +kernel)

set_option maxRecDepth 40000 in
private theorem block3_2_2 {q X : ℕ} (hq : q.Prime) (hb : Blocked 3 q X)
    (hg : 2 ∣ X+2) : q ∈ [2] := by
  have hh4 := hb shift4 hg
  have hh5 := hb shift5 hg
  exact common hq (Nat.dvd_gcd hh4 hh5) _ (by simp only [List.forall_mem_cons]; norm_num)
    (by decide +kernel)

set_option maxRecDepth 40000 in
private theorem block5_2_2 {q X : ℕ} (hq : q.Prime) (hb : Blocked 5 q X)
    (hg : 2 ∣ X+2) : q ∈ [2, 3, 7] := by
  have hh6 := hb shift6 hg
  have hh7 := hb shift7 hg
  have hh8 := hb shift8 hg
  have hh9 := hb shift9 hg
  exact common hq (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hh6 hh7) hh8) hh9) _ (by simp only [List.forall_mem_cons]; norm_num)
    (by decide +kernel)

set_option maxRecDepth 40000 in
private theorem block7_4_4 {q X : ℕ} (hq : q.Prime) (hb : Blocked 7 q X)
    (hg : 4 ∣ X+4) : q ∈ [2, 3, 5, 11, 13, 17] := by
  have hh10 := hb shift10 hg
  have hh11 := hb shift11 hg
  have hh12 := hb shift12 hg
  exact common hq (Nat.dvd_gcd (Nat.dvd_gcd hh10 hh11) hh12) _ (by simp only [List.forall_mem_cons]; norm_num)
    (by decide +kernel)

private theorem pair5_7 (a b : ℕ) : Realized (5^a*7^b) := by
  refine two_directions (p:=5) (q:=7) (by decide) (by decide) (by decide) ?_ ?_ a b
  · exact supply (d:=4) (s:=1) [(2,3)]
      (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)
  · exact supply (d:=6) (s:=1) [(2,2), (3,1)]
      (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)

private theorem pair7_11 (a b : ℕ) : Realized (7^a*11^b) := by
  refine two_directions (p:=7) (q:=11) (by decide) (by decide) (by decide) ?_ ?_ a b
  · exact supply (d:=3) (s:=1) [(2,2), (19,1)]
      (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)
  · exact supply (d:=10) (s:=1) [(2,9), (191,1)]
      (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)

private theorem pair7_13 (a b : ℕ) : Realized (7^a*13^b) := by
  refine two_directions (p:=7) (q:=13) (by decide) (by decide) (by decide) ?_ ?_ a b
  · exact supply (d:=2) (s:=1) [(2,5), (3,3), (5,1)]
      (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)
  · exact supply (d:=12) (s:=1) [(2,1), (3,2)]
      (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)

private theorem pair7_17 (a b : ℕ) : Realized (7^a*17^b) := by
  refine two_directions (p:=7) (q:=17) (by decide) (by decide) (by decide) ?_ ?_ a b
  · exact supply (d:=6) (s:=1) [(13,1)]
      (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)
  · exact supply (d:=16) (s:=1) [(2,7), (3,1)]
      (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)

theorem above3 (q a b : ℕ) (hq : q.Prime) (h : 5 ≤ q) : Realized (3^a*q^b) := by
  by_contra bad
  obtain ⟨t,_,blocked,_⟩ := obstruction (p:=3) (q:=q) (by decide) hq (by omega) bad
  by_cases hd1 : 2 ∣ a+t+1+1
  · have hm := block3_2_1 hq blocked hd1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have hm := block3_2_2 hq blocked (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

theorem above5 (q a b : ℕ) (hq : q.Prime) (h : 11 ≤ q) : Realized (5^a*q^b) := by
  by_contra bad
  obtain ⟨t,_,blocked,_⟩ := obstruction (p:=5) (q:=q) (by decide) hq (by omega) bad
  by_cases hd1 : 2 ∣ a+t+1+1
  · have hm := block5_2_1 hq blocked hd1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have hm := block5_2_2 hq blocked (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

theorem above7 (q a b : ℕ) (hq : q.Prime) (h : 19 ≤ q) : Realized (7^a*q^b) := by
  by_contra bad
  obtain ⟨t,_,blocked,_⟩ := obstruction (p:=7) (q:=q) (by decide) hq (by omega) bad
  by_cases hd1 : 2 ∣ a+t+1+1
  · have hm := block7_2_1 hq blocked hd1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  by_cases hd2 : 4 ∣ a+t+1+2
  · have hm := block7_4_2 hq blocked hd2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have hm := block7_4_4 hq blocked (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

theorem ordered {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (exc : ¬ (p = 2 ∧ q = 3)) (small : p ≤ 7) (a b : ℕ) : Realized (p^a*q^b) := by
  have hp' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> first | omega | norm_num at hp
  rcases hp' with rfl|rfl|rfl|rfl
  · by_cases h : 5 ≤ q
    · exact two_prime a b q hq h
    have h3 : q = 3 := by interval_cases q <;> first | omega | norm_num at hq
    subst q
    exact (exc ⟨rfl,rfl⟩).elim
  · have h : 5 ≤ q := by
      by_contra hh
      have : q = 4 := by omega
      subst q
      norm_num at hq
    exact above3 q a b hq h
  · by_cases h : 11 ≤ q
    · exact above5 q a b hq h
    have h7 : q = 7 := by interval_cases q <;> first | omega | norm_num at hq
    subst q
    exact pair5_7 a b
  · by_cases h : 19 ≤ q
    · exact above7 q a b hq h
    have hq' : q = 11 ∨ q = 13 ∨ q = 17 := by
      interval_cases q <;> first | omega | norm_num at hq
    rcases hq' with rfl|rfl|rfl
    · exact pair7_11 a b
    · exact pair7_13 a b
    · exact pair7_17 a b

end A162657.Pair

/-!
# Combining a correction from the p-part with a correction from the q-part

This uses the residue certificates of @renatocastro33 (notes #1449999 and
#1451541) for small congruences. A separate multiplier handles the last
congruence, using both the congruence and the order of p modulo q.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657
open Finset ArithmeticFunction

theorem self_supply {p q g s : ℕ} (terms : List (ℕ × ℕ))
    (primes : ∀ t ∈ terms, t.1.Prime)
    (cert : let Z := (terms.map (fun t => t.1^t.2)).prod
            let W := (terms.map (fun t => (t.1^(t.2+1)-1)/(t.1-1))).prod
            (terms.map (fun t => t.1^t.2)).Pairwise Nat.Coprime ∧
            p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < Z ∧ Nat.Coprime (p*q) Z ∧
            p^s ∣ W ∧ Nat.Coprime (p*q) (W/p^s) ∧
            ¬ q ∣ (p^s-1)/(p-1) ∧ Z ∣ (p^g-1)/(p-1)*W) :
    ∀ a b : ℕ, (¬ p ∣ ∑ i ∈ range (b+1),q^i) → q ∣ (∑ i ∈ range (a+1),p^i) →
      g ∣ a+s+1 → Realized (p^a*q^b) := by
  let Z := (terms.map (fun t => t.1^t.2)).prod
  let W := (terms.map (fun t => (t.1^(t.2+1)-1)/(t.1-1))).prod
  obtain ⟨sep,hp,hq,hne,hz,hc,hw,hv,hq0,hpay⟩ := cert
  intro a b hn h hd
  have wt : sigma 1 Z = W := factor_weight terms primes sep
  have cw : W = p^s * (W/p^s) := (Nat.mul_div_cancel' hw).symm
  have cu := (hp.coprime_iff_not_dvd.mpr hn).mul_left
    (hq.coprime_iff_not_dvd.mpr (not_dvd_S q b hq))
  rw [← Nat.geomSum_eq hp.two_le] at hq0 hpay
  apply pay_aux (Z:=Z) (t:=s) hp hq hne hz hc _ (cu.mul_right hv) (break_cross h hq0)
  · have e : Z ∣ (∑ i ∈ range (a+s+1),p^i)*W :=
      hpay.trans (mul_dvd_mul (geom_multiple hd) (dvd_refl _))
    rw [cw, mul_left_comm] at e
    have f := ((Nat.coprime_mul_iff_left.mp hc).1.symm.pow_right s).dvd_of_dvd_mul_left e
    rw [← mul_assoc, mul_right_comm]
    exact f.mul_right _
  · rw [wt,cw,mul_left_comm]

theorem fixed_supply {p q d s : ℕ} (terms : List (ℕ × ℕ))
    (primes : ∀ t ∈ terms, t.1.Prime)
    (cert : let Z := (terms.map (fun t => t.1^t.2)).prod
            let W := (terms.map (fun t => (t.1^(t.2+1)-1)/(t.1-1))).prod
            (terms.map (fun t => t.1^t.2)).Pairwise Nat.Coprime ∧
            p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < Z ∧ Nat.Coprime (p*q) Z ∧
            p^s ∣ W ∧ Nat.Coprime (p*q) (W/p^s) ∧
            ¬ q ∣ (p^s-1)/(p-1) ∧ Z ∣ (q^d-1)/(q-1)*W) :
    ∀ a b : ℕ, d ∣ b+1 → Realized (p^a*q^b) := by
  obtain ⟨sep,hp,hq,hne,hz,hc,hw,hv,hq0,hpay⟩ := cert
  intro a b hd
  have wt := factor_weight terms primes sep
  rw [← Nat.geomSum_eq hp.two_le] at hq0
  rw [← Nat.geomSum_eq hq.two_le] at hpay
  refine rescue (s:=s) hp hq hne hz hc ?_ hv hq0 ?_
  · rw [wt, Nat.mul_div_cancel' hw]
  · rw [wt]
    exact hpay.trans (mul_dvd_mul (geom_multiple hd) (dvd_refl _))

theorem pair_combined {p q d L : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (test : 0 < d ∧ q ∣ (p^d-1)/(p-1) ∧
      (∀ j : Fin d, j.val ≠ 0 → ¬ q ∣ (p^j.val-1)/(p-1)))
    (forward : ∀ a b : ℕ, p ∣ (∑ i ∈ range (b+1),q^i) → Realized (p^a*q^b))
    (simple : ∀ a b : ℕ, (¬ p ∣ ∑ i ∈ range (b+1),q^i) → q ∣ (∑ i ∈ range (a+1),p^i) →
      ¬ L ∣ a+1 → Realized (p^a*q^b))
    (backward : ∀ b a : ℕ, Nat.lcm d L ∣ a+1 → Realized (q^b*p^a))
    (a b : ℕ) : Realized (p^a*q^b) := by
  apply two_directions hp hq hne forward _ a b
  intro j i h
  rw [mul_comm]
  by_cases hn : p ∣ ∑ k ∈ range (j+1),q^k
  · exact forward i j hn
  by_cases hl : L ∣ i+1
  · have hd := period_divisor hp test.1 test.2.1 test.2.2 h
    rw [mul_comm]
    exact backward j i (Nat.lcm_dvd hd hl)
  exact simple i j hn h hl

end A162657

/-!
# Small Lucas certificates for the auxiliary primes in the 11 family

The fast modular arithmetic and Lucas test are copied from the verified
OEIS A005115 reduction cited below. The numerical certificates are specific
to A162657.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a005115.R1.H1.R1.lean#L33-L75 (via LTS Wiki)
private def modPow (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := modPow (b * b % m) (e / 2) m
    if e % 2 = 0 then half else b * half % m

private lemma modPow_eq : ∀ (e b m : ℕ), modPow b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b m
    cases e with
    | zero => simp [modPow]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
      have hrec := ih ((k + 1) / 2) hlt (b * b % m) m
      unfold modPow
      rw [if_neg (Nat.succ_ne_zero k)]
      dsimp only
      rw [hrec, ← Nat.pow_mod (b * b) ((k + 1) / 2) m, ← pow_two, ← pow_mul]
      split_ifs with heven
      · have hmul : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [hmul]
      · have hmul : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [Nat.mul_mod_mod, ← pow_succ', hmul]

private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma zmod_pow_eq_one_iff {n g e : ℕ} (hn : 1 < n) :
    ((g : ZMod n) ^ e = 1) ↔ modPow g e n = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [modPow_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  change g ^ e % n = 1 % n ↔ g ^ e % n = 1
  rw [Nat.mod_eq_of_lt hn]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a005115.R1.H1.R1.lean#L76-L83 (via LTS Wiki)
private lemma checked_lucas_fast (n g : ℕ) (L : List ℕ) (hn : 1 < n)
    (fact : n - 1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : modPow g (n - 1) n = 1)
    (rest : ∀ q ∈ L, modPow g ((n - 1) / q) n ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) ((zmod_pow_eq_one_iff hn).mpr one)
  intro q hq dv
  have hmem := prime_mem_product hq L pr (fact ▸ dv)
  exact (mt (zmod_pow_eq_one_iff hn).mp) (rest q hmem)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem prime_aux_30187 : Nat.Prime 30187 := by
  apply checked_lucas_fast 30187 5 [2, 3, 3, 3, 13, 43] (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem prime_aux_619256119 : Nat.Prime 619256119 := by
  apply checked_lucas_fast 619256119 3 [2, 3, 13, 263, 30187] (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num [prime_aux_30187]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem prime_aux_3937230404603 : Nat.Prime 3937230404603 := by
  apply checked_lucas_fast 3937230404603 5 [2, 11, 17, 17, 619256119] (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num [prime_aux_619256119]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem prime_aux_236503 : Nat.Prime 236503 := by
  apply checked_lucas_fast 236503 3 [2, 3, 3, 7, 1877] (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem prime_aux_281357 : Nat.Prime 281357 := by
  apply checked_lucas_fast 281357 2 [2, 2, 31, 2269] (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem prime_aux_32637413 : Nat.Prime 32637413 := by
  apply checked_lucas_fast 32637413 2 [2, 2, 29, 281357] (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num [prime_aux_281357]
  · decide +kernel
  · decide +kernel

end A162657

/-!
# Two-prime families including every 11^a q^b with 13 ≤ q ≤ 100 prime

The order tests are exact. The two directions cover all exponent pairs.
For five primes the second direction also uses the four small congruences
in 'eleven_residues', as indicated in @renatocastro33's desk note #1451541.
This file also covers 13 and 17, the second pair in note #1450000.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657
open Finset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem self2_1 (q : ℕ) (hq : q ∈ [43, 59, 71, 83, 211]) :
    ∀ a b : ℕ, (¬ 11 ∣ ∑ i ∈ range (b+1),q^i) →
      q ∣ (∑ i ∈ range (a+1),(11:ℕ)^i) → 2 ∣ a+1+1 → Realized (11^a*q^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  apply self_supply (g:=2) (s:=1) z pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> unfold z <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem self3_1 (q : ℕ) (hq : q ∈ [43, 59, 71, 83, 211]) :
    ∀ a b : ℕ, (¬ 11 ∣ ∑ i ∈ range (b+1),q^i) →
      q ∣ (∑ i ∈ range (a+1),(11:ℕ)^i) → 3 ∣ a+1+1 → Realized (11^a*q^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,1), (7,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  apply self_supply (g:=3) (s:=1) z pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> unfold z <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem self3_2 (q : ℕ) (hq : q ∈ [43, 59, 71, 83, 211]) :
    ∀ a b : ℕ, (¬ 11 ∣ ∑ i ∈ range (b+1),q^i) →
      q ∣ (∑ i ∈ range (a+1),(11:ℕ)^i) → 3 ∣ a+2+1 → Realized (11^a*q^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,7), (3,4), (5,1), (7,1), (17,1), (19,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  apply self_supply (g:=3) (s:=2) z pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> unfold z <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem self4_2 (q : ℕ) (hq : q ∈ [43, 59, 71, 83, 211]) :
    ∀ a b : ℕ, (¬ 11 ∣ ∑ i ∈ range (b+1),q^i) →
      q ∣ (∑ i ∈ range (a+1),(11:ℕ)^i) → 4 ∣ a+2+1 → Realized (11^a*q^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,7), (3,4), (17,1), (31,1), (61,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  apply self_supply (g:=4) (s:=2) z pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> unfold z <;> decide +kernel

theorem eleven_residues (q : ℕ) (hq : q ∈ [43, 59, 71, 83, 211]) :
    ∀ a b : ℕ, (¬ 11 ∣ ∑ i ∈ range (b+1),q^i) →
      q ∣ (∑ i ∈ range (a+1),(11:ℕ)^i) → ¬ 12 ∣ a+1 → Realized (11^a*q^b) := by
  intro a b hn h hl
  have test : ∀ x : Fin 12, 12 ∣ x.val ∨ 2 ∣ x.val+1 ∨ 3 ∣ x.val+1 ∨
      3 ∣ x.val+2 ∨ 4 ∣ x.val+2 := by decide
  have hm := Nat.mod_modEq (a+1) 12
  have h₂ := hm.add_right 2
  rw [show a+1+2 = a+2+1 by omega] at h₂
  rcases test ⟨(a+1)%12, Nat.mod_lt _ (by decide)⟩ with he|he|he|he|he
  · exact (hl ((hm.dvd_iff (dvd_refl 12)).mp he)).elim
  · exact self2_1 q hq a b hn h (((hm.add_right 1).dvd_iff (by decide : 2 ∣ 12)).mp he)
  · exact self3_1 q hq a b hn h (((hm.add_right 1).dvd_iff (by decide : 3 ∣ 12)).mp he)
  · exact self3_2 q hq a b hn h ((h₂.dvd_iff (by decide : 3 ∣ 12)).mp he)
  · exact self4_2 q hq a b hn h ((h₂.dvd_iff (by decide : 4 ∣ 12)).mp he)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from13to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(13:ℕ)^i) → Realized (11^a*13^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (7,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to13 :
    ∀ a b : ℕ, 13 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (13^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (3,2) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=12) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_13 (a b : ℕ) : Realized (11^a*13^b) :=
  two_directions (p:=11) (q:=13) (by decide) (by decide) (by decide)
    from13to11 from11to13 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from17to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(17:ℕ)^i) → Realized (11^a*17^b) := by
  let z : List (ℕ × ℕ) :=
    [ (3,4), (71,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=2) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to17 :
    ∀ a b : ℕ, 17 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (17^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,7), (3,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=16) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_17 (a b : ℕ) : Realized (11^a*17^b) :=
  two_directions (p:=11) (q:=17) (by decide) (by decide) (by decide)
    from17to11 from11to17 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from19to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(19:ℕ)^i) → Realized (11^a*19^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to19 :
    ∀ a b : ℕ, 19 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (19^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,2), (3,1), (7,2) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=3) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_19 (a b : ℕ) : Realized (11^a*19^b) :=
  two_directions (p:=11) (q:=19) (by decide) (by decide) (by decide)
    from19to11 from11to19 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from23to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(23:ℕ)^i) → Realized (11^a*23^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,3), (3,4), (5,1), (3937230404603,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_aux_3937230404603,by simp⟩
  exact supply (d:=11) (s:=2) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to23 :
    ∀ a b : ℕ, 23 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (23^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,10), (5,2), (31,1), (199,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=22) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_23 (a b : ℕ) : Realized (11^a*23^b) :=
  two_directions (p:=11) (q:=23) (by decide) (by decide) (by decide)
    from23to11 from11to23 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from29to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(29:ℕ)^i) → Realized (11^a*29^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,5), (3,4), (5,1), (7,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=2) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to29 :
    ∀ a b : ℕ, 29 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (29^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,27), (3,3), (5,3), (7,1), (13,1), (19,1),
      (31,1), (61,1), (113,1), (127,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=28) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_29 (a b : ℕ) : Realized (11^a*29^b) :=
  two_directions (p:=11) (q:=29) (by decide) (by decide) (by decide)
    from29to11 from11to29 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from31to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(31:ℕ)^i) → Realized (11^a*31^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,13), (3,2), (5,1), (7,1), (13,1), (43,1),
      (127,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=5) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to31 :
    ∀ a b : ℕ, 31 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (31^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,4), (3,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=30) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_31 (a b : ℕ) : Realized (11^a*31^b) :=
  two_directions (p:=11) (q:=31) (by decide) (by decide) (by decide)
    from31to11 from11to31 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from37to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(37:ℕ)^i) → Realized (11^a*37^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (7,1), (31,1), (41,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=5) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to37 :
    ∀ a b : ℕ, 37 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (37^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,8), (3,1), (7,1), (73,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=6) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_37 (a b : ℕ) : Realized (11^a*37^b) :=
  two_directions (p:=11) (q:=37) (by decide) (by decide) (by decide)
    from37to11 from11to37 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from41to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(41:ℕ)^i) → Realized (11^a*41^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (7,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to41 :
    ∀ a b : ℕ, 41 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (41^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,7), (3,7), (5,3), (13,2), (17,1), (61,2) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=40) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_41 (a b : ℕ) : Realized (11^a*41^b) :=
  two_directions (p:=11) (q:=41) (by decide) (by decide) (by decide)
    from41to11 from11to41 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from43to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(43:ℕ)^i) → Realized (11^a*43^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=2) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to43 :
    ∀ a b : ℕ, 84 ∣ b+1 → Realized (43^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,13), (3,3), (5,1), (127,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact fixed_supply (d:=84) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_43 (a b : ℕ) : Realized (11^a*43^b) :=
  pair_combined (p:=11) (q:=43) (d:=7) (L:=12) (by decide) (by decide)
    (by decide) (by decide +kernel) from43to11 (eleven_residues 43 (by decide))
    from11to43 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from47to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(47:ℕ)^i) → Realized (11^a*47^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,7), (3,4), (5,1), (17,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=5) (s:=2) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to47 :
    ∀ a b : ℕ, 47 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (47^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,22), (3,6), (7,1), (13,2), (23,1), (31,1),
      (61,1), (83,1), (137,1), (547,1), (829,1), (1013,1),
      (1093,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=46) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_47 (a b : ℕ) : Realized (11^a*47^b) :=
  two_directions (p:=11) (q:=47) (by decide) (by decide) (by decide)
    from47to11 from11to47 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from53to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(53:ℕ)^i) → Realized (11^a*53^b) := by
  let z : List (ℕ × ℕ) :=
    [ (131,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=5) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to53 :
    ∀ a b : ℕ, 53 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (53^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,24), (3,3), (19,1), (23,1), (31,1), (137,1),
      (547,1), (911,1), (1093,1), (1801,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=26) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_53 (a b : ℕ) : Realized (11^a*53^b) :=
  two_directions (p:=11) (q:=53) (by decide) (by decide) (by decide)
    from53to11 from11to53 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from59to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(59:ℕ)^i) → Realized (11^a*59^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (7,1), (31,1), (41,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=5) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to59 :
    ∀ a b : ℕ, 348 ∣ b+1 → Realized (59^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,57), (3,17), (5,7), (7,4), (13,3), (17,3),
      (19,2), (23,1), (29,1), (31,1), (37,2), (47,1),
      (61,1), (67,1), (79,1), (127,1), (157,1), (233,1),
      (313,1), (349,1), (379,1), (467,1), (757,1), (1103,1),
      (2801,1), (236503,1), (32637413,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_aux_236503, prime_aux_32637413,by simp⟩
  exact fixed_supply (d:=348) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_59 (a b : ℕ) : Realized (11^a*59^b) :=
  pair_combined (p:=11) (q:=59) (d:=58) (L:=12) (by decide) (by decide)
    (by decide) (by decide +kernel) from59to11 (eleven_residues 59 (by decide))
    from11to59 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from61to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(61:ℕ)^i) → Realized (11^a*61^b) := by
  let z : List (ℕ × ℕ) :=
    [ (131,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to61 :
    ∀ a b : ℕ, 61 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (61^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,11), (3,5), (5,2), (7,2), (13,2), (19,1),
      (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=4) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_61 (a b : ℕ) : Realized (11^a*61^b) :=
  two_directions (p:=11) (q:=61) (by decide) (by decide) (by decide)
    from61to11 from11to61 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from67to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(67:ℕ)^i) → Realized (11^a*67^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,1), (3,4), (5,1), (89,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=11) (s:=2) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to67 :
    ∀ a b : ℕ, 67 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (67^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,8), (3,1), (7,1), (37,2), (73,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=66) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_67 (a b : ℕ) : Realized (11^a*67^b) :=
  two_directions (p:=11) (q:=67) (by decide) (by decide) (by decide)
    from67to11 from11to67 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from71to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(71:ℕ)^i) → Realized (11^a*71^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2221,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=5) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to71 :
    ∀ a b : ℕ, 420 ∣ b+1 → Realized (71^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,34), (3,3), (5,3), (7,3), (13,1), (19,1),
      (31,1), (127,1), (211,1), (431,1), (1723,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact fixed_supply (d:=420) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_71 (a b : ℕ) : Realized (11^a*71^b) :=
  pair_combined (p:=11) (q:=71) (d:=70) (L:=12) (by decide) (by decide)
    (by decide) (by decide +kernel) from71to11 (eleven_residues 71 (by decide))
    from11to71 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from73to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(73:ℕ)^i) → Realized (11^a*73^b) := by
  let z : List (ℕ × ℕ) :=
    [ (131,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to73 :
    ∀ a b : ℕ, 73 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (73^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,8), (3,1), (7,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=72) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_73 (a b : ℕ) : Realized (11^a*73^b) :=
  two_directions (p:=11) (q:=73) (by decide) (by decide) (by decide)
    from73to11 from11to73 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from79to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(79:ℕ)^i) → Realized (11^a*79^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to79 :
    ∀ a b : ℕ, 79 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (79^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (157,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=39) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_79 (a b : ℕ) : Realized (11^a*79^b) :=
  two_directions (p:=11) (q:=79) (by decide) (by decide) (by decide)
    from79to11 from11to79 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from83to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(83:ℕ)^i) → Realized (11^a*83^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to83 :
    ∀ a b : ℕ, 492 ∣ b+1 → Realized (83^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,14), (3,2), (5,2), (7,3), (13,1), (19,2),
      (31,2), (127,1), (151,1), (331,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact fixed_supply (d:=492) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_83 (a b : ℕ) : Realized (11^a*83^b) :=
  pair_combined (p:=11) (q:=83) (d:=41) (L:=12) (by decide) (by decide)
    (by decide) (by decide +kernel) from83to11 (eleven_residues 83 (by decide))
    from11to83 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from89to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(89:ℕ)^i) → Realized (11^a*89^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,1), (31,1), (67,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=11) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to89 :
    ∀ a b : ℕ, 89 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (89^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,10), (3,1), (23,1), (199,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=22) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_89 (a b : ℕ) : Realized (11^a*89^b) :=
  two_directions (p:=11) (q:=89) (by decide) (by decide) (by decide)
    from89to11 from11to89 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from97to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(97:ℕ)^i) → Realized (11^a*97^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,7), (3,4), (5,1), (17,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=5) (s:=2) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to97 :
    ∀ a b : ℕ, 97 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (97^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (13,2), (61,2) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=48) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_97 (a b : ℕ) : Realized (11^a*97^b) :=
  two_directions (p:=11) (q:=97) (by decide) (by decide) (by decide)
    from97to11 from11to97 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from109to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(109:ℕ)^i) → Realized (11^a*109^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,1), (5,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=2) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to109 :
    ∀ a b : ℕ, 109 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (109^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,35), (3,7), (5,7), (7,3), (13,3), (17,1),
      (19,3), (31,1), (37,1), (41,1), (61,1), (271,1),
      (541,1), (379,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=108) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_109 (a b : ℕ) : Realized (11^a*109^b) :=
  two_directions (p:=11) (q:=109) (by decide) (by decide) (by decide)
    from109to11 from11to109 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from113to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(113:ℕ)^i) → Realized (11^a*113^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,3), (3,4), (5,1), (251,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=5) (s:=2) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to113 :
    ∀ a b : ℕ, 113 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (113^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,27), (3,11), (5,5), (7,3), (13,2), (17,1),
      (19,1), (29,2), (31,1), (37,1), (43,2), (61,2),
      (67,1), (73,1), (97,1), (449,1), (1933,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=56) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_113 (a b : ℕ) : Realized (11^a*113^b) :=
  two_directions (p:=11) (q:=113) (by decide) (by decide) (by decide)
    from113to11 from11to113 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from127to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(127:ℕ)^i) → Realized (11^a*127^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to127 :
    ∀ a b : ℕ, 127 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (127^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (7,2), (19,2) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=63) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_127 (a b : ℕ) : Realized (11^a*127^b) :=
  two_directions (p:=11) (q:=127) (by decide) (by decide) (by decide)
    from127to11 from11to127 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from151to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(151:ℕ)^i) → Realized (11^a*151^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to151 :
    ∀ a b : ℕ, 151 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (151^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,14), (3,1), (5,3), (7,1), (19,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=75) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_151 (a b : ℕ) : Realized (11^a*151^b) :=
  two_directions (p:=11) (q:=151) (by decide) (by decide) (by decide)
    from151to11 from11to151 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from181to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(181:ℕ)^i) → Realized (11^a*181^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,9), (3,2), (5,1), (7,1), (13,1), (31,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=5) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to181 :
    ∀ a b : ℕ, 181 ∣ (∑ i ∈ range (b+1),(11:ℕ)^i) → Realized (181^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,2), (7,2), (19,3), (37,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=90) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_181 (a b : ℕ) : Realized (11^a*181^b) :=
  two_directions (p:=11) (q:=181) (by decide) (by decide) (by decide)
    from181to11 from11to181 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from211to11 :
    ∀ a b : ℕ, 11 ∣ (∑ i ∈ range (b+1),(211:ℕ)^i) → Realized (11^a*211^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,1), (3,4), (53,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=10) (s:=2) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from11to211 :
    ∀ a b : ℕ, 420 ∣ b+1 → Realized (211^a*11^b) := by
  let z : List (ℕ × ℕ) :=
    [ (421,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact fixed_supply (d:=420) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair11_211 (a b : ℕ) : Realized (11^a*211^b) :=
  pair_combined (p:=11) (q:=211) (d:=35) (L:=12) (by decide) (by decide)
    (by decide) (by decide +kernel) from211to11 (eleven_residues 211 (by decide))
    from11to211 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from17to13 :
    ∀ a b : ℕ, 13 ∣ (∑ i ∈ range (b+1),(17:ℕ)^i) → Realized (13^a*17^b) := by
  let z : List (ℕ × ℕ) :=
    [ (3,2) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=6) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem from13to17 :
    ∀ a b : ℕ, 17 ∣ (∑ i ∈ range (b+1),(13:ℕ)^i) → Realized (17^a*13^b) := by
  let z : List (ℕ × ℕ) :=
    [ (2,7), (3,1), (7,1) ]
  have pr : ∀ t ∈ z, t.1.Prime := by
    simp only [z,List.forall_mem_cons]
    norm_num
  exact supply (d:=4) (s:=1) z pr (by unfold z; decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pair13_17 (a b : ℕ) : Realized (13^a*17^b) :=
  two_directions (p:=13) (q:=17) (by decide) (by decide) (by decide)
    from17to13 from13to17 a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem eleven_to_hundred (q a b : ℕ) (hq : q.Prime) (hlo : 13 ≤ q) (hhi : q ≤ 100) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors,d : ℕ) : ℚ) / (m : ℚ)).den = 11^a*q^b := by
  have h : ∀ t : Fin 101, t.val.Prime → 13 ≤ t.val → t.val ∈ [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] := by
    decide +kernel
  have hv : q ∈ [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] := h ⟨q,by omega⟩ hq hlo
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pair11_13 a b
  · exact pair11_17 a b
  · exact pair11_19 a b
  · exact pair11_23 a b
  · exact pair11_29 a b
  · exact pair11_31 a b
  · exact pair11_37 a b
  · exact pair11_41 a b
  · exact pair11_43 a b
  · exact pair11_47 a b
  · exact pair11_53 a b
  · exact pair11_59 a b
  · exact pair11_61 a b
  · exact pair11_67 a b
  · exact pair11_71 a b
  · exact pair11_73 a b
  · exact pair11_79 a b
  · exact pair11_83 a b
  · exact pair11_89 a b
  · exact pair11_97 a b

end A162657

/-!
# A table of auxiliary primes verified by Lucas tests

The search tree stores blocks of 24 integers. Each proof below certifies
a new interval of indices using only the already verified prefix.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.JointPrimes
open A162657.CheckedPrimes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private def block (j : ℕ) : ℕ × ℕ :=
  if j < 30 then
    if j < 15 then
      if j < 7 then
        if j < 3 then
          if j < 1 then
            (7,0xb34e7c98f0debb6abd5a94a7ce97264468b0e14182)
          else
            if j < 2 then
              (8,0xdfd3c7c5c1bfb5b3ada7a39d97958b89837f716d6b676561)
            else
              (9,0xb3d86bb5ba8d2e7b399bcce4b1b8cc561f0d83c05f6f177ba5cae3)
        else
          if j < 5 then
            if j < 4 then
              (9,0xfbfcfd7e7eff4f9fcde4f0777b7d8ebf4ba3cce471b85bfdeeeb6f)
            else
              (10,0xa5693a3687a0e819de6b9a66597e5995e519063b8e6338b6238760b825fd)
          else
            if j < 6 then
              (10,0xd7f5bd5747cef35caf29c7701be6f5bbee7b8eddb5ecfb16bdaceaba96a1)
            else
              (11,0x84f0960dc1981f02603bf17caf7debbcb78eee5d9bad752e85c7b8b6eedcdb8b6d)
      else
        if j < 11 then
          if j < 9 then
            if j < 8 then
              (11,0xa3745e8ad11a133f670ccf99b30658ca393b24e45c7f8d318e2ec4f89311621c3f)
            else
              (11,0xc2f84703dfbbe776eeadd1b9f72ee4db3b5b6aed3d9fb33656c9d65abb54694d27)
          else
            if j < 10 then
              (11,0xe8bc9f8ff13e13bf77def7db3b4f66ec5d77ab750e9dd0b9e732e4dc938bf11e1f)
            else
              (12,0x85184183382181580f7e17db7d37c97c37b579f79d78d78b77977376d76175775575174f)
        else
          if j < 13 then
            if j < 12 then
              (12,0x9ef9d999b98997796b95f94f94d94993592f92391d9079058ef8c38bd8ad88385f85d859)
            else
              (12,0xbb7b9bb7bb6fb51b47b3fb23af1ae5ad9acfaaba9fa99a97a8ba85a6fa57a49a1fa139f7)
          else
            if j < 14 then
              (12,0xdd5dbdda3d8dd8bd87d55d3fd21cf7ce5ce3cb5c95c91c77c6dc61c31c2fc25c11be9bdd)
            else
              (12,0xfd3fd1fb5fa7f59f53f47f29f25f17f0bf07ef9ed1ec3eb1e9be4be35e2fe27df3de7ddb)
    else
      if j < 22 then
        if j < 18 then
          if j < 16 then
            (13,0x9ddcd5e65b307966cafe41b1ef8d5c69e2c7145857c28e13b091843c2160f7079828c0fe006fe9)
          else
            if j < 17 then
              (13,0xbcdde56f1b777b87db6ed9f6a9b3ad9a6c375bbacdd5f6acf543a9bd4aea2f505a50d1368773ed)
            else
              (13,0xda3ecef663ae3d5ceab754f981cbce547293933c6ce34718389dc42e1ff0fb843c0ee01efff7f3)
        else
          if j < 20 then
            if j < 19 then
              (13,0xfddfe97f33f4bf80fb77ce3e2ff05f717b13d7deb1f4d7a47d09e70f2d7933c33df7ee476d7b4f)
            else
              (14,0x8fbe3b18e5638f8ca62a38826203875e1c785ce14f850613584360ff83b60e382e607d81de04d80b5fff)
          else
            if j < 21 then
              (14,0xae36b6fabeea5fa9569a1a60e95da4168bda14683da07e777983e5f7965e58d94064df93764d7932e40b)
            else
              (14,0xd4ef491d1b7437d06f2f3cb2f2c9c7ff1d5c70f0fdc16f03bc0a6f51bac6e1fb686d71b106c35afcebeb)
      else
        if j < 26 then
          if j < 24 then
            if j < 23 then
              (14,0xfb6fec3f997e33f8a7e05f6d7d03f3c7badee9fb89e7bf865e1077dfdf27701dae76afd967623d66757d)
            else
              (15,0x98c330065ddca7d92e72466486c85b90b31ca638bc6798b5f14ae214c3af871b09ce10cc13b82430456085beef)
          else
            if j < 25 then
              (15,0xa7ff4e7e9c7d2e5a593491690dd1a3a34345e68b8d149a26b43b6871d03f9e0f3ad6748ce799c3337866d8cc93)
            else
              (15,0xc6878b570e6e191c19b814effddf77be7779d6ecadd17b97f71d6de4db0fb5df65d6bf2d69bab0b53dea54d413)
        else
          if j < 28 then
            if j < 27 then
              (15,0xfd73f567e33fbebf1bbe187c1af71debd7d62fa92f38de51fc90f903f15de09fbe777bcee17d8e7ad67543e4ab)
            else
              (16,0xa291a1eda0f39e959e2d9cf19ba79b63993b98f99751963595359373931f92e78fe18e518e0186cf85cd854b84058243)
          else
            if j < 29 then
              (16,0xc623c551c1ffc031becfba29b7c1b449b413b281b1e5b107b105b041aa17a9eba943a795a793a60da5e3a5a7a32ba2c5)
            else
              (17,0x8df8c69ce2a3314b98a05c3dee1cff06938291c0725fb6ef0d371ffb8ca5c576e14f6ca7b6245a8d2d033680ab3ed59c16ca8d)
  else
    if j < 45 then
      if j < 37 then
        if j < 33 then
          if j < 31 then
            (17,0xc321e174701377ce7bddedb69ed4836541aa0fd41869ccf4ae9a346d14867d1f3dbf9c0fcc3fe58d72961939fc85b639671c03)
          else
            if j < 32 then
              (17,0xed0cf56479be7cc03e51df12ff79d7ba13db57ed93f6707b29fd92bea63f50c7a64bd232e82e73e4396f7c99fe3b5f14eb89c1)
            else
              (18,0xaaaaea83fa435e839f9e2ce74c79cdf66e9d987f65cc78a20e090b7fffdfb6d7deddf4717cb05ed677afa5e58d78615e031780a5dcf3)
        else
          if j < 35 then
            if j < 34 then
              (18,0xf55e7c869ee79fb333e9e9f7637dcfaf71c5dbc975d89cfdcf2defc53a70e69c33ef0341be15eda7bb5d8ebeefaf64eb931abe56af19)
            else
              (19,0x92567201fe3f4bc7a538eda31ba9e2946c4ea9887c7101be18bdc219182aff048c6007bbfdcd7f8f2fee9df7b7be8817c6a6f78f5ebe8bd663)
          else
            if j < 36 then
              (19,0xd911ba1b173f72e6329cbcc3923070542dcbf1b5abb6825ec498d8745ae66357bdeae52d507fa9eff4bce695d1ce88f9b12f30fe652c2c9a8f)
            else
              (20,0x9d7e39c54d94b1392edb925ff925b791507900fd8f8798e6c78dbc98daf78cd178a0598404f824d17ffff7f9157f74d777d77725576aad76577750e5)
      else
        if j < 41 then
          if j < 39 then
            if j < 38 then
              (20,0xd3bbbd3069d2329d1c7bcfdc9ccbe7c955fc33ebbf89dbf287bd703bacfdb55f1b49bbb2d7db0cb9b087fabdedaaaada7339a4f2d9fe539e9b99da3b)
            else
              (21,0xc1196de6ff6c36ab5ea67aab4ad42406882f33fe799e93ac8fb2e26ccb080a9790d1bc34c5e030ee28d970b38b84f05bf71edfa5d6dabbb68945b24dad468f)
          else
            if j < 40 then
              (22,0x861f76166c183497e07b17802a5de2b73747b8dc5925714915c29056f4eadb8f216d7225b41596cbe95b0d5d6bef9daf78b64dc2d92abd63e56d8c77b623f1582dc1)
            else
              (22,0xc9b85725a1dc71ee70465bc02e56e4851b554f6ccf0bb31b0ec60cbaf0b76bb9fdaaaaae9b043a5ac2684f899e93a66d935962856507a593f76e318ef8b2e2e26cc9)
        else
          if j < 43 then
            if j < 42 then
              (23,0xb7b0035b2cfeb32b0d57531aa92075464fe94369d25097a3cf8f45ba3684f88cd940b9a88431406ae24558c2b20d7f7bc6e1482dc28ffb7c4396f7936d5a2a5a33c0b2de41)
            else
              (24,0x9da8339d737d99517f94d55d93f76d8eeefb8cc4df8befc18bc97b8868b5853af58389017faaa17a48d178cf8378adcb73042f70789769dd5d68cf036171436108a360e0ab5d1393)
          else
            if j < 44 then
              (25,0x9b98d0cdbf58e65fdf7302a25872d4bc210fae0df9aaf841b57b23d8bc7262de1e1e2ef6c45749e25b91d18daac3a6d4bf5167a610b343ba586d262c2e2855d21dba8fe795427c429e74bb)
            else
              (26,0x8b0db3e17d3f381e46ee045f4b806146dd9c1df74b3abdce5a3b7367cfdcbb2eb6ed0155baa92d6dd5d55b6095f6bef9c5a5277967dc1d59d6b3f644f28567c33959bdac5538f41547e1854b6243)
    else
      if j < 52 then
        if j < 48 then
          if j < 46 then
            (27,0xc1e460773f8566e0fa69db7195ba65549b47f2e9e8c80b9ca0d29b927f19717902a5e6594ebc5b615735b5bed3d20c5943882b25f1cb55a20beaad178551ddd5a9a839f52d890a967cd851779d0a2cb8b1)
          else
            if j < 47 then
              (28,0xc013c99bfdf5cfb9fc2b1b86fe5fac33cb7a3f974da1ebbd19ef95379d8753b9ce3e79991773d96cff4f8f5e5ab8b2316f83473ab7f296f57b23d8978d7fbf77bf36374c49bf7439e9d6949de36755a0d65804d1)
            else
              (30,0x8a86eb4e1609a8d83b27c6e01cc4757f5279a5c967b2b72172b4dc20d0db6fc7e97da9b72d35ecc1d8d711488b5bbc38bd61e19ef523be8cd23915df41fc4885068e7554109b2f4f4437d33bde0a1cdedc5a935c01a9ccac0bf1)
        else
          if j < 50 then
            if j < 49 then
              (31,0xcb9631cb8ba9a76f174b3bae1171133c1ca458b77c189be84203e2c9f0878193575acb16cd6bbdfd47b3fb6dda89568591c7ecb2a15457b30763ad24802155bce85eaaaaaaad39485d2a67f597d4ba5879e93a464dd25e2270a4722bbd)
            else
              (33,0x904cdbf7c04dae46ddb2c95e6ebc6660173fdd438b8db6bfddc202df92c6e3aae762ea69dbb01a0fd056dbbfc32aebbc99156ffb45aab4ca559551d78192a4f6b5494b87ab93a3f8748a5171c87ca7fffffff38db6bfd9a74ce484d1f7fd2266128a35)
          else
            if j < 51 then
              (34,0xedbf68dcfabd91777e0511658f40cb57b3c3208d567029222b1b128dd8868028bb239b594ed0e4ff2cb1592f8bd0263d6ba8538ce893a6df257fc6178c60ba7dd2b61f9971b6d7fbd9edfb36b6760ceeb59a6873ef5bbbf88456bc50c1d523cf55ed47153929)
            else
              (36,0xf17c063f5eaa150cafe23940087c3208d563c1cad85e1b60ab9a59a0c233b0fa05380e3d9111b1fc18db57566f8ce893a6d8b015d2678295e5b6181d9e9a577b2661a6f6b3c6f16168774a73959062c1275255b96a35149d8d83503badeff4a2fcf64b494d0bce74580ae933)
      else
        if j < 56 then
          if j < 54 then
            if j < 53 then
              (38,0xc80cba7af71cf13d113a8954a303674a4822619a624c96c66034d3a7d96c7d8f42e4fa95ea0781aa2b6605fe7b45bcb7a7e3cf77de7db6f65171b6d7ea156f61b70a15062199ce53e704a5574ed67f516d1f703ee0946448de17d1711f6b2142ade1df350708fc3c3414af2db04ff2785529)
            else
              (42,0x84352fede7607d00e8eff7a826046635811d8a6209581585ac4dd512a94606952bb447defd0af84a1a053ab903c833cd7f7b9d4bb241ece35cf48a3293d821204e33e8cf47f47fb37851e4d0e9852c78be031fa71c652843704483db3409911beb3c228c40ecf4d2b71035456cc043cf762a2250f00202080437a3db8b85)
          else
            if j < 55 then
              (45,0xa075f0c25f9b863f443f9ad89be5204cfabd7a3b7c5094fc8024416aa492496db6dcfe4b4eede467bac6922111366a34ea53e9605616b136ca787ce8d05a4d9778c8df12608b1de03892c33ab344ec83f62cbbb663e731720c031d7c59d87458e627b4233f47296a7077f631c8d97b12916d5c66c7348b5ce5791f044eea084b5a22608b1de039)
            else
              (50,0xde501263b49470fc98f9bd38f923d6e35c17f64396eb7e01298fd5c7ae4234dee5367fdae6158e3eb907c4352d9787f4a4dd2bd0b5766c4248425296b5bdf1918a2661ac445e29889566b3151385990dcac3f501f67e16d0d169c23047042d72ec8797910a70e79b8de8c2659a6356b9708cb1fa3cdd74210812209d21071cc673a865c1b39a3ca6f3505ae5d90f2f24164c4ff76c51)
        else
          if j < 58 then
            if j < 57 then
              (57,0xe507b2749acc98d7babcdc75343f636eca6d138d7eaa498647d1ab16134eb7457905a5095eeaf371d4d0fcacf3833ab4afae524c323e8d58b124243f5a8a0df590db0d666bc22ec724947cd0a02d6219c29476703d10fc76f62273a2b85c58e4ea5739942494af01e6052a10b043f0d993a10473a2354dd9aa81e54db23ad29c40b484aedaab8ae052af327531959020114b6fcce3580fece5515b6de4079487e7b2f8de0379af7034d837)
            else
              (72,0x82509d937c9544892f80a5f40e429f596d6b72ed024a0c1b4425211c3b8c480d7b7480a508b241b97d24cc73ff0789772a779a9d21010764880cfe18d04079073d5e166a7a12079f059af26638e1ba836504adbdb32ae4646b3b01e7e38da15b35c2cf00dc7e284e9273fb790051ac5db5911fae2d002e9b34551e43c199001fffffffffffffff0018f80cca0d16a3070015b3b44d6968db4f000ae6f415b56c8793000a2e7710f9f583eb0008112264cd9bb77f00065225066868d187000465970bb965b73900025277877b21066f000232cb85dcb2db9d)
          else
            if j < 59 then
              (131,0xc9e5624590bbd85792b024dda2996db2a0000aef07097b6d42181e7867f435b104000025f822d887e986c70d5c6d9924d480000202795cefe6317f0b55559b3baf900000067d3e94d9d26009c5daf9269e6200000091fdea6bf5b1f21ecfbf786b2a4000000f2e4f77356073e0c28106d4d67800000177395752cc9c65f679f88ce0e10000001e29bd3d2f693580f71776e37ca0000001979bb209ee51723f1b1c436f6c0000000ee3559081fc0ffdf03c96c49b800000004c43ed911db157193ae0de7370000000043936bf601138140ee2e2eec20000000005fbb97f66cde2d6f7aa167440000000002f35f1311520214760e354c8000000000120a085dbb48c13bc5ced7d00000000000fa1eee22bb32b9ae83c916000000000002090c7a3fdfbc7017f7044000000000001f002e066389e5eacc34b80000000000002332ebacceedfe714b4f000000000000011f91b4a413e4d5a9f16000000000000022618d9c3705ab7b2384000000000000011d61a82a5745a51cf98000000000000008895b733be4dd8b627)
            else
              (161,0x138776781549b351708ae37df7d404b6a1beb80b716c351cd0cdc7d207bc7f8bda2339e5699c94fa280000237d52463a71050764c8f67af594f84866240000075e3c09150536bdb47247873348966737a200000011f7047dc11f7047db823ee08fb823ee09)

private def digit (i : ℕ) : ℕ :=
  let p := block (i/24)
  (p.2 >>> (p.1 * (i%24))) % 2^p.1

private theorem start : Prefix digit 1 := by
  intro i h
  have e : i = 0 := by omega
  rw [e, show digit 0 = 2 by decide +kernel]
  exact Nat.prime_two

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests49 : List Test :=
  [⟨2,[0]⟩,
   ⟨2,[0]⟩,
   ⟨3,[0,1]⟩,
   ⟨2,[0,2]⟩,
   ⟨2,[0,1]⟩,
   ⟨3,[0]⟩,
   ⟨2,[0,1]⟩,
   ⟨5,[0,4]⟩,
   ⟨2,[0,3]⟩,
   ⟨3,[0,1,2]⟩,
   ⟨2,[0,1]⟩,
   ⟨6,[0,2]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨5,[0,8]⟩,
   ⟨2,[0,5]⟩,
   ⟨2,[0,9]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨7,[0,2,3]⟩,
   ⟨5,[0,1]⟩,
   ⟨3,[0,1,5]⟩,
   ⟨2,[0,12]⟩,
   ⟨3,[0,4]⟩,
   ⟨5,[0,1]⟩,
   ⟨2,[0,2]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨2,[0,15]⟩,
   ⟨6,[0,1]⟩,
   ⟨3,[0,3]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨2,[0,2,5]⟩,
   ⟨3,[0,6]⟩,
   ⟨2,[0,1,8]⟩,
   ⟨2,[0,11]⟩,
   ⟨6,[0,1,2]⟩,
   ⟨5,[0,1,5]⟩,
   ⟨2,[0,1]⟩,
   ⟨5,[0,22]⟩,
   ⟨2,[0,13]⟩,
   ⟨2,[0,23]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨19,[0,2,7]⟩,
   ⟨5,[0,1]⟩,
   ⟨2,[0,3]⟩,
   ⟨3,[0,1,4]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨3,[0,1,11]⟩,
   ⟨2,[0,29]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done49 : Prefix digit 49 :=
  extend_run start tests49 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests97 : List Test :=
  [⟨6,[0,1,7]⟩,
   ⟨3,[0,9]⟩,
   ⟨7,[0,3,6]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨6,[0,2]⟩,
   ⟨3,[0]⟩,
   ⟨5,[0,31]⟩,
   ⟨2,[0,18]⟩,
   ⟨6,[0,1,2]⟩,
   ⟨5,[0,1,8]⟩,
   ⟨3,[0,2,3]⟩,
   ⟨3,[0,1,14]⟩,
   ⟨2,[0,20]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨17,[0,2,10]⟩,
   ⟨10,[0,1,5]⟩,
   ⟨2,[0,21]⟩,
   ⟨3,[0,1,2,4]⟩,
   ⟨10,[0,1,3]⟩,
   ⟨2,[0,39]⟩,
   ⟨2,[0,1,9]⟩,
   ⟨3,[0,4]⟩,
   ⟨7,[0,40]⟩,
   ⟨6,[0,1,17]⟩,
   ⟨2,[0,1,10]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨5,[0,42]⟩,
   ⟨2,[0,24]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨3,[0,2]⟩,
   ⟨21,[0,1,6]⟩,
   ⟨2,[0,4,7]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨7,[0,2,13]⟩,
   ⟨5,[0,1]⟩,
   ⟨15,[0,1,20]⟩,
   ⟨2,[0,5,6]⟩,
   ⟨3,[0,3]⟩,
   ⟨13,[0,1,7]⟩,
   ⟨2,[0,2,8]⟩,
   ⟨3,[0,1,3,4]⟩,
   ⟨2,[0,50]⟩,
   ⟨13,[0,51]⟩,
   ⟨3,[0,1]⟩,
   ⟨2,[0,2,3]⟩,
   ⟨7,[0,1,22]⟩,
   ⟨5,[0,53]⟩,
   ⟨2,[0,30]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done97 : Prefix digit 97 :=
  extend_run done49 tests97 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests145 : List Test :=
  [⟨3,[0,2,5]⟩,
   ⟨2,[0,1,9]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨2,[0,1,3,5]⟩,
   ⟨2,[0,33]⟩,
   ⟨2,[0,59]⟩,
   ⟨3,[0,19]⟩,
   ⟨3,[0,1,2,7]⟩,
   ⟨5,[0,1]⟩,
   ⟨3,[0,11]⟩,
   ⟨7,[0,5,8]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨3,[0,1,25]⟩,
   ⟨2,[0,1,6]⟩,
   ⟨3,[0,3,4]⟩,
   ⟨2,[0,1,26]⟩,
   ⟨3,[0,1,2,3]⟩,
   ⟨3,[0,2]⟩,
   ⟨11,[0,1,27]⟩,
   ⟨5,[0,6,7]⟩,
   ⟨2,[0,37]⟩,
   ⟨2,[0,3,14]⟩,
   ⟨2,[0,1,2,4]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨2,[0,5]⟩,
   ⟨5,[0,4,10]⟩,
   ⟨3,[0,1,2,8]⟩,
   ⟨2,[0,2,3]⟩,
   ⟨2,[0,1,16]⟩,
   ⟨11,[0,71]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨6,[0,1,17]⟩,
   ⟨3,[0,1,12]⟩,
   ⟨5,[0,3,15]⟩,
   ⟨3,[0,1,2]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨6,[0,2,7]⟩,
   ⟨11,[0,1]⟩,
   ⟨2,[0,45]⟩,
   ⟨3,[0,25]⟩,
   ⟨3,[0,1,2]⟩,
   ⟨2,[0,2,12]⟩,
   ⟨2,[0,3,16]⟩,
   ⟨11,[0,80]⟩,
   ⟨2,[0,1,19]⟩,
   ⟨2,[0,1,4,5]⟩,
   ⟨5,[0,82]⟩,
   ⟨2,[0,1,20]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done145 : Prefix digit 145 :=
  extend_run done97 tests145 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests193 : List Test :=
  [⟨3,[0,2,4]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨5,[0,85]⟩,
   ⟨2,[0,1,35]⟩,
   ⟨17,[0,2,3,5]⟩,
   ⟨3,[0,9]⟩,
   ⟨5,[0,1,5]⟩,
   ⟨2,[0,2,14]⟩,
   ⟨2,[0,4,13]⟩,
   ⟨3,[0,3,6]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨6,[0,2,24]⟩,
   ⟨5,[0,93]⟩,
   ⟨6,[0,1,2,4]⟩,
   ⟨7,[0,1,22]⟩,
   ⟨11,[0,1,3]⟩,
   ⟨14,[0,2,26]⟩,
   ⟨5,[0,1,13]⟩,
   ⟨3,[0,1,39]⟩,
   ⟨3,[0,31]⟩,
   ⟨7,[0,1,2,3]⟩,
   ⟨2,[0,2,15]⟩,
   ⟨3,[0,1,16]⟩,
   ⟨3,[0,1,41]⟩,
   ⟨2,[0,2,28]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨3,[0,32]⟩,
   ⟨5,[0,7,9]⟩,
   ⟨2,[0,1,10]⟩,
   ⟨2,[0,1,4,6]⟩,
   ⟨11,[0,1,14]⟩,
   ⟨17,[0,2,8]⟩,
   ⟨5,[0,3,22]⟩,
   ⟨2,[0,1,2,5]⟩,
   ⟨7,[0,2,16]⟩,
   ⟨2,[0,106]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨3,[0,7]⟩,
   ⟨2,[0,62]⟩,
   ⟨3,[0,1,2,12]⟩,
   ⟨7,[0,1,5]⟩,
   ⟨2,[0,4,9]⟩,
   ⟨6,[0,3,8]⟩,
   ⟨10,[0,1]⟩,
   ⟨2,[0,2,5]⟩,
   ⟨6,[0,1,3,10]⟩,
   ⟨2,[0,117]⟩,
   ⟨13,[0,118]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done193 : Prefix digit 193 :=
  extend_run done145 tests193 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests241 : List Test :=
  [⟨13,[0,1,2,4]⟩,
   ⟨3,[0,2,6]⟩,
   ⟨2,[0,3]⟩,
   ⟨2,[0,1,2,8]⟩,
   ⟨2,[0,8,10]⟩,
   ⟨6,[0,1,3,6]⟩,
   ⟨3,[0,40]⟩,
   ⟨7,[0,126]⟩,
   ⟨3,[0,1,52]⟩,
   ⟨2,[0,2,9]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨3,[0,1]⟩,
   ⟨3,[0,2,11]⟩,
   ⟨2,[0,1,5,7]⟩,
   ⟨5,[0,130]⟩,
   ⟨14,[0,1,10]⟩,
   ⟨2,[0,73]⟩,
   ⟨2,[0,3,27]⟩,
   ⟨2,[0,133]⟩,
   ⟨2,[0,1,2,6]⟩,
   ⟨5,[0,1,54]⟩,
   ⟨3,[0,24]⟩,
   ⟨19,[0,7,12]⟩,
   ⟨3,[0,1,9]⟩,
   ⟨2,[0,2,36]⟩,
   ⟨5,[0,3,29]⟩,
   ⟨7,[0,1,18]⟩,
   ⟨3,[0,5,10]⟩,
   ⟨2,[0,79]⟩,
   ⟨11,[0,1,8]⟩,
   ⟨2,[0,1,33]⟩,
   ⟨2,[0,1,14]⟩,
   ⟨3,[0,15]⟩,
   ⟨3,[0,3,17]⟩,
   ⟨3,[0,1,3,12]⟩,
   ⟨2,[0,83]⟩,
   ⟨2,[0,1,2,9]⟩,
   ⟨2,[0,1,24]⟩,
   ⟨7,[0,1,20]⟩,
   ⟨10,[0,1,4]⟩,
   ⟨2,[0,7,14]⟩,
   ⟨6,[0,1,34]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨6,[0,2,41]⟩,
   ⟨5,[0,149]⟩,
   ⟨3,[0,1,2,17]⟩,
   ⟨2,[0,1,2,10]⟩,
   ⟨14,[0,2,4,6]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done241 : Prefix digit 241 :=
  extend_run done193 tests241 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests289 : List Test :=
  [⟨10,[0,1,5]⟩,
   ⟨2,[0,3,18]⟩,
   ⟨6,[0,1,64]⟩,
   ⟨3,[0,16]⟩,
   ⟨2,[0,2,7]⟩,
   ⟨2,[0,154]⟩,
   ⟨3,[0,51]⟩,
   ⟨2,[0,2,43]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨2,[0,92]⟩,
   ⟨3,[0,1,2,5]⟩,
   ⟨2,[0,6,9]⟩,
   ⟨2,[0,1,66]⟩,
   ⟨5,[0,1,22]⟩,
   ⟨5,[0,3,4,5]⟩,
   ⟨3,[0,1,2,18]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨5,[0,161]⟩,
   ⟨2,[0,4,14]⟩,
   ⟨3,[0,2,5]⟩,
   ⟨2,[0,164]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨3,[0,3,7]⟩,
   ⟨10,[0,1,23]⟩,
   ⟨2,[0,2,27]⟩,
   ⟨3,[0,1,3,6]⟩,
   ⟨7,[0,1,4]⟩,
   ⟨2,[0,1,2,11]⟩,
   ⟨2,[0,5,13]⟩,
   ⟨2,[0,7,16]⟩,
   ⟨19,[0,1,30]⟩,
   ⟨2,[0,105]⟩,
   ⟨3,[0,1,2,3,4]⟩,
   ⟨2,[0,4,15]⟩,
   ⟨2,[0,3,38]⟩,
   ⟨13,[0,2,14]⟩,
   ⟨2,[0,7,10]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨3,[0,2,3,6]⟩,
   ⟨5,[0,1,77]⟩,
   ⟨11,[0,4,28]⟩,
   ⟨6,[0,2,52]⟩,
   ⟨5,[0,3,39]⟩,
   ⟨6,[0,2,17]⟩,
   ⟨2,[0,183]⟩,
   ⟨17,[0,1,2,3]⟩,
   ⟨5,[0,10,12]⟩,
   ⟨6,[0,1,2,6]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done289 : Prefix digit 289 :=
  extend_run done241 tests289 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests337 : List Test :=
  [⟨2,[0,187]⟩,
   ⟨7,[0,2,3,11]⟩,
   ⟨3,[0,3,14]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨7,[0,1,2,23]⟩,
   ⟨2,[0,120]⟩,
   ⟨2,[0,7,19]⟩,
   ⟨7,[0,2,57]⟩,
   ⟨5,[0,1,29]⟩,
   ⟨3,[0,1,35]⟩,
   ⟨3,[0,1,2,3,5]⟩,
   ⟨3,[0,1,88]⟩,
   ⟨3,[0,68]⟩,
   ⟨2,[0,6,12]⟩,
   ⟨3,[0,2,3]⟩,
   ⟨2,[0,1,2,7]⟩,
   ⟨7,[0,200]⟩,
   ⟨5,[0,1,5,11]⟩,
   ⟨3,[0,41]⟩,
   ⟨5,[0,3,4,7]⟩,
   ⟨2,[0,5,29]⟩,
   ⟨10,[0,1,2,4]⟩,
   ⟨17,[0,210]⟩,
   ⟨2,[0,1,4,8]⟩,
   ⟨11,[0,1,30]⟩,
   ⟨3,[0,43]⟩,
   ⟨6,[0,1,3,11]⟩,
   ⟨7,[0,215]⟩,
   ⟨7,[0,1,2,5]⟩,
   ⟨7,[0,1,4]⟩,
   ⟨7,[0,1,2,15]⟩,
   ⟨11,[0,2,4,9]⟩,
   ⟨5,[0,1,18]⟩,
   ⟨10,[0,2,3,8]⟩,
   ⟨2,[0,1,57]⟩,
   ⟨2,[0,6,24]⟩,
   ⟨6,[0,1,2,4]⟩,
   ⟨6,[0,1,3,21]⟩,
   ⟨22,[0,1,2,3]⟩,
   ⟨3,[0,1,2,29]⟩,
   ⟨2,[0,141]⟩,
   ⟨3,[0,1,105]⟩,
   ⟨2,[0,228]⟩,
   ⟨2,[0,1,6]⟩,
   ⟨2,[0,2,69]⟩,
   ⟨2,[0,1,61]⟩,
   ⟨7,[0,1,2,16]⟩,
   ⟨2,[0,1,44]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done337 : Prefix digit 337 :=
  extend_run done289 tests337 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests385 : List Test :=
  [⟨3,[0,1,106]⟩,
   ⟨2,[0,1,2,3,6]⟩,
   ⟨5,[0,236]⟩,
   ⟨15,[0,1,2,4]⟩,
   ⟨2,[0,1,25]⟩,
   ⟨2,[0,10,16]⟩,
   ⟨7,[0,1,3,23]⟩,
   ⟨3,[0,2,14]⟩,
   ⟨2,[0,244]⟩,
   ⟨5,[0,1,21]⟩,
   ⟨3,[0,91]⟩,
   ⟨5,[0,1,114]⟩,
   ⟨2,[0,2,3,4]⟩,
   ⟨5,[0,248]⟩,
   ⟨2,[0,1,6,7]⟩,
   ⟨13,[0,2,24]⟩,
   ⟨13,[0,2,6,8]⟩,
   ⟨2,[0,11,15]⟩,
   ⟨3,[0,93]⟩,
   ⟨5,[0,255]⟩,
   ⟨2,[0,1,2,18]⟩,
   ⟨3,[0,4,8]⟩,
   ⟨10,[0,1,2]⟩,
   ⟨3,[0,96]⟩,
   ⟨2,[0,1,122]⟩,
   ⟨3,[0,1,3,4]⟩,
   ⟨5,[0,1,9]⟩,
   ⟨3,[0,6,10]⟩,
   ⟨2,[0,1,7,11]⟩,
   ⟨2,[0,3,35]⟩,
   ⟨3,[0,1,2,14]⟩,
   ⟨3,[0,2,15]⟩,
   ⟨2,[0,167]⟩,
   ⟨2,[0,263]⟩,
   ⟨7,[0,2,3,17]⟩,
   ⟨3,[0,2,5,6]⟩,
   ⟨2,[0,2,23]⟩,
   ⟨3,[0,1,53]⟩,
   ⟨5,[0,3,6,7]⟩,
   ⟨11,[0,1,2,6]⟩,
   ⟨2,[0,1,2,3,4]⟩,
   ⟨7,[0,281]⟩,
   ⟨2,[0,1,78]⟩,
   ⟨11,[0,2,92]⟩,
   ⟨6,[0,1,79]⟩,
   ⟨6,[0,1,2,4]⟩,
   ⟨2,[0,2,25]⟩,
   ⟨6,[0,1,2,6]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done385 : Prefix digit 385 :=
  extend_run done337 tests385 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests433 : List Test :=
  [⟨2,[0,1,143]⟩,
   ⟨7,[0,1,83]⟩,
   ⟨7,[0,1,2,4]⟩,
   ⟨3,[0,2,56]⟩,
   ⟨7,[0,295]⟩,
   ⟨3,[0,1,3,13]⟩,
   ⟨3,[0,1,2,41]⟩,
   ⟨2,[0,1,148]⟩,
   ⟨3,[0,1,4,22]⟩,
   ⟨2,[0,2,4]⟩,
   ⟨10,[0,2,3,21]⟩,
   ⟨2,[0,1,26]⟩,
   ⟨2,[0,1,8,12]⟩,
   ⟨5,[0,1,51]⟩,
   ⟨2,[0,1,91]⟩,
   ⟨3,[0,2,9]⟩,
   ⟨6,[0,1,3,33]⟩,
   ⟨2,[0,1,2,5]⟩,
   ⟨5,[0,5,48]⟩,
   ⟨3,[0,1,3,4,5]⟩,
   ⟨2,[0,4,32]⟩,
   ⟨5,[0,1,95]⟩,
   ⟨5,[0,1,7,15]⟩,
   ⟨2,[0,2,110]⟩,
   ⟨5,[0,11,22]⟩,
   ⟨3,[0,1,2,12]⟩,
   ⟨2,[0,213]⟩,
   ⟨2,[0,1,2,8]⟩,
   ⟨2,[0,216]⟩,
   ⟨11,[0,1,2,4,7]⟩,
   ⟨2,[0,1,98]⟩,
   ⟨10,[0,1,2,3]⟩,
   ⟨10,[0,1,4]⟩,
   ⟨3,[0,77]⟩,
   ⟨19,[0,1,2,15]⟩,
   ⟨3,[0,1,2,13]⟩,
   ⟨3,[0,136]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨6,[0,2,37]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨3,[0,1,74]⟩,
   ⟨2,[0,1,103]⟩,
   ⟨22,[0,1,2,7]⟩,
   ⟨2,[0,1,10,11]⟩,
   ⟨13,[0,1,2,9]⟩,
   ⟨2,[0,2,6,12]⟩,
   ⟨5,[0,333]⟩,
   ⟨6,[0,1,2,50]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done433 : Prefix digit 433 :=
  extend_run done385 tests433 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests481 : List Test :=
  [⟨2,[0,4,9]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨7,[0,2,4,5]⟩,
   ⟨2,[0,1,78]⟩,
   ⟨7,[0,1,2,17]⟩,
   ⟨2,[0,4,38]⟩,
   ⟨5,[0,1,3,4]⟩,
   ⟨3,[0,150]⟩,
   ⟨2,[0,1,4,29]⟩,
   ⟨2,[0,1,3,23]⟩,
   ⟨2,[0,344]⟩,
   ⟨2,[0,1,6,11]⟩,
   ⟨13,[0,1,2,3]⟩,
   ⟨2,[0,1,2,30]⟩,
   ⟨2,[0,2,134]⟩,
   ⟨5,[0,350]⟩,
   ⟨3,[0,92]⟩,
   ⟨2,[0,2,21]⟩,
   ⟨3,[0,10]⟩,
   ⟨14,[0,1,2,23]⟩,
   ⟨17,[0,1,67]⟩,
   ⟨6,[0,1,2]⟩,
   ⟨2,[0,10,31]⟩,
   ⟨17,[0,1,2,3,5]⟩,
   ⟨2,[0,9,19]⟩,
   ⟨2,[0,1,5,15]⟩,
   ⟨3,[0,1,2,58]⟩,
   ⟨6,[0,1,3,4]⟩,
   ⟨5,[0,1,69]⟩,
   ⟨3,[0,1,8,17]⟩,
   ⟨2,[0,3,13]⟩,
   ⟨5,[0,12,26]⟩,
   ⟨6,[0,1,2,14]⟩,
   ⟨7,[0,2,6]⟩,
   ⟨5,[0,3,7]⟩,
   ⟨5,[0,1,3,9]⟩,
   ⟨2,[0,1,197]⟩,
   ⟨3,[0,1,4,31]⟩,
   ⟨5,[0,17,19]⟩,
   ⟨5,[0,1,202]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨2,[0,4,5,10]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨6,[0,1,11,12]⟩,
   ⟨10,[0,1,4,8]⟩,
   ⟨3,[0,104]⟩,
   ⟨3,[0,1,3,20]⟩,
   ⟨2,[0,3,118]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done481 : Prefix digit 481 :=
  extend_run done433 tests481 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests529 : List Test :=
  [⟨2,[0,6,58]⟩,
   ⟨7,[0,2,8,12]⟩,
   ⟨2,[0,3,67]⟩,
   ⟨22,[0,1,4,5]⟩,
   ⟨3,[0,11]⟩,
   ⟨2,[0,1,23]⟩,
   ⟨5,[0,6,60]⟩,
   ⟨17,[0,13,29]⟩,
   ⟨5,[0,380]⟩,
   ⟨5,[0,383]⟩,
   ⟨7,[0,2,5,21]⟩,
   ⟨2,[0,2,26]⟩,
   ⟨7,[0,1,2,13]⟩,
   ⟨7,[0,1,4,21]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨2,[0,292]⟩,
   ⟨5,[0,1,3,4,8]⟩,
   ⟨7,[0,1,11]⟩,
   ⟨2,[0,1,3,13]⟩,
   ⟨5,[0,4,6,9]⟩,
   ⟨2,[0,394]⟩,
   ⟨3,[0,1,6,28]⟩,
   ⟨10,[0,1,150]⟩,
   ⟨5,[0,3,4,20]⟩,
   ⟨13,[0,1,2]⟩,
   ⟨2,[0,1,8,12]⟩,
   ⟨7,[0,1,16]⟩,
   ⟨3,[0,127]⟩,
   ⟨3,[0,2,20]⟩,
   ⟨5,[0,403]⟩,
   ⟨5,[0,1,22]⟩,
   ⟨3,[0,132]⟩,
   ⟨3,[0,8,18]⟩,
   ⟨2,[0,411]⟩,
   ⟨2,[0,1,258]⟩,
   ⟨14,[0,1,2,4,7]⟩,
   ⟨2,[0,1,4,43]⟩,
   ⟨2,[0,1,167]⟩,
   ⟨13,[0,1,21]⟩,
   ⟨3,[0,2,5]⟩,
   ⟨5,[0,1,4,44]⟩,
   ⟨2,[0,423]⟩,
   ⟨2,[0,1,5,7]⟩,
   ⟨5,[0,12,37]⟩,
   ⟨10,[0,2,4,17]⟩,
   ⟨3,[0,9]⟩,
   ⟨2,[0,1,132]⟩,
   ⟨6,[0,1,3,37]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done529 : Prefix digit 529 :=
  extend_run done481 tests529 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests577 : List Test :=
  [⟨3,[0,2,3]⟩,
   ⟨2,[0,5,12]⟩,
   ⟨3,[0,11,14]⟩,
   ⟨3,[0,1,274]⟩,
   ⟨3,[0,6,26]⟩,
   ⟨3,[0,2,4]⟩,
   ⟨19,[0,1,2,3,6]⟩,
   ⟨5,[0,435]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨5,[0,1,78]⟩,
   ⟨11,[0,2,206]⟩,
   ⟨11,[0,1,2,30]⟩,
   ⟨11,[0,1,2,96]⟩,
   ⟨6,[0,1,7,18]⟩,
   ⟨23,[0,1,2,5]⟩,
   ⟨7,[0,1,7,32]⟩,
   ⟨2,[0,4,71]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨5,[0,1,5,6]⟩,
   ⟨2,[0,7,80]⟩,
   ⟨7,[0,1,4]⟩,
   ⟨2,[0,9,58]⟩,
   ⟨6,[0,2,219]⟩,
   ⟨7,[0,1,2,40]⟩,
   ⟨2,[0,1,2,11]⟩,
   ⟨10,[0,2,3,6]⟩,
   ⟨3,[0,97]⟩,
   ⟨3,[0,1,4,8]⟩,
   ⟨17,[0,1,2,14]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨7,[0,1,4,31]⟩,
   ⟨5,[0,471]⟩,
   ⟨14,[0,1,127]⟩,
   ⟨3,[0,1,5,48]⟩,
   ⟨6,[0,1,158]⟩,
   ⟨3,[0,2,4,12]⟩,
   ⟨11,[0,1,67]⟩,
   ⟨7,[0,1,4,8]⟩,
   ⟨3,[0,2,89]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨2,[0,2,4,6]⟩,
   ⟨3,[0,275]⟩,
   ⟨5,[0,3,6,21]⟩,
   ⟨2,[0,1,3,48]⟩,
   ⟨2,[0,1,71]⟩,
   ⟨3,[0,7]⟩,
   ⟨3,[0,5,14]⟩,
   ⟨2,[0,1,4]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done577 : Prefix digit 577 :=
  extend_run done529 tests577 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests625 : List Test :=
  [⟨3,[0,4,29]⟩,
   ⟨3,[0,3,23]⟩,
   ⟨10,[0,1,3,6]⟩,
   ⟨7,[0,1,10]⟩,
   ⟨10,[0,1,80]⟩,
   ⟨2,[0,1,8,20]⟩,
   ⟨29,[0,2,3,6]⟩,
   ⟨5,[0,491]⟩,
   ⟨5,[0,1,3,6,9]⟩,
   ⟨2,[0,385]⟩,
   ⟨2,[0,386]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨3,[0,190]⟩,
   ⟨10,[0,1,4,21]⟩,
   ⟨3,[0,117]⟩,
   ⟨2,[0,1,13]⟩,
   ⟨2,[0,1,10,29]⟩,
   ⟨7,[0,1,2,5]⟩,
   ⟨11,[0,1,146]⟩,
   ⟨2,[0,2,166]⟩,
   ⟨6,[0,1,2,8,10]⟩,
   ⟨5,[0,3,4,33]⟩,
   ⟨5,[0,5,139]⟩,
   ⟨2,[0,1,6,46]⟩,
   ⟨10,[0,1,3,13]⟩,
   ⟨3,[0,1,2,9]⟩,
   ⟨2,[0,5,81]⟩,
   ⟨2,[0,1,2,129]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨2,[0,2,49]⟩,
   ⟨7,[0,26,29]⟩,
   ⟨3,[0,1,2,3,11]⟩,
   ⟨5,[0,1,4,23]⟩,
   ⟨2,[0,17,24]⟩,
   ⟨3,[0,1,192]⟩,
   ⟨11,[0,2,280]⟩,
   ⟨2,[0,15,29]⟩,
   ⟨17,[0,1,2,5,10]⟩,
   ⟨2,[0,1,6,51]⟩,
   ⟨6,[0,1,360]⟩,
   ⟨7,[0,1,2,3,5]⟩,
   ⟨2,[0,513]⟩,
   ⟨2,[0,1,2,3,16]⟩,
   ⟨3,[0,3,47]⟩,
   ⟨2,[0,4,103]⟩,
   ⟨3,[0,2,4,8]⟩,
   ⟨7,[0,1,2,3,4]⟩,
   ⟨2,[0,1,2,142]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done625 : Prefix digit 625 :=
  extend_run done577 tests625 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests673 : List Test :=
  [⟨6,[0,1,2,25]⟩,
   ⟨7,[0,1,2,49]⟩,
   ⟨3,[0,1,3,119]⟩,
   ⟨3,[0,1,3,4,17]⟩,
   ⟨5,[0,1,9,12]⟩,
   ⟨2,[0,1,279]⟩,
   ⟨14,[0,2,8]⟩,
   ⟨2,[0,2,202]⟩,
   ⟨7,[0,1,2,3,33]⟩,
   ⟨2,[0,1,2,5]⟩,
   ⟨5,[0,4,10,13]⟩,
   ⟨10,[0,1,2,6,9]⟩,
   ⟨2,[0,1,3,6]⟩,
   ⟨21,[0,1,2,6,16]⟩,
   ⟨5,[0,1,5,13]⟩,
   ⟨6,[0,1,3,4]⟩,
   ⟨3,[0,3,36]⟩,
   ⟨5,[0,1,27]⟩,
   ⟨2,[0,2,3,5,6]⟩,
   ⟨3,[0,1,6,63]⟩,
   ⟨5,[0,548]⟩,
   ⟨13,[0,1,3,42]⟩,
   ⟨3,[0,2,137]⟩,
   ⟨2,[0,555]⟩,
   ⟨3,[0,3,6,19]⟩,
   ⟨2,[0,1,4,14]⟩,
   ⟨2,[0,469]⟩,
   ⟨7,[0,2,3,6,9]⟩,
   ⟨3,[0,19]⟩,
   ⟨5,[0,1,4,8]⟩,
   ⟨3,[0,176]⟩,
   ⟨5,[0,571]⟩,
   ⟨3,[0,1,415]⟩,
   ⟨3,[0,1,50]⟩,
   ⟨2,[0,1,166]⟩,
   ⟨2,[0,486]⟩,
   ⟨5,[0,1,56]⟩,
   ⟨3,[0,2,4,23]⟩,
   ⟨2,[0,4,232]⟩,
   ⟨2,[0,577]⟩,
   ⟨5,[0,1,9,49]⟩,
   ⟨10,[0,1,10]⟩,
   ⟨2,[0,15,42]⟩,
   ⟨2,[0,1,6,45]⟩,
   ⟨3,[0,1,3,28]⟩,
   ⟨2,[0,13,52]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨2,[0,4,153]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done673 : Prefix digit 673 :=
  extend_run done625 tests673 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests721 : List Test :=
  [⟨2,[0,2,363]⟩,
   ⟨5,[0,3,5,50]⟩,
   ⟨5,[0,6,185]⟩,
   ⟨2,[0,497]⟩,
   ⟨2,[0,23,52]⟩,
   ⟨6,[0,1,2,4,5]⟩,
   ⟨2,[0,2,3,112]⟩,
   ⟨2,[0,3,5,51]⟩,
   ⟨3,[0,1,12,16]⟩,
   ⟨7,[0,1,2,14]⟩,
   ⟨2,[0,507]⟩,
   ⟨3,[0,1,3,5,22]⟩,
   ⟨10,[0,1,2,4,8]⟩,
   ⟨10,[0,1,3,6]⟩,
   ⟨2,[0,1,5,44]⟩,
   ⟨5,[0,1,114]⟩,
   ⟨29,[0,1,2,3]⟩,
   ⟨3,[0,3,8,11]⟩,
   ⟨3,[0,1,3,177]⟩,
   ⟨7,[0,1,2,12]⟩,
   ⟨3,[0,1,10,23]⟩,
   ⟨3,[0,3,4,12]⟩,
   ⟨2,[0,3,339]⟩,
   ⟨11,[0,1,9,34]⟩,
   ⟨3,[0,1,16,34]⟩,
   ⟨18,[0,1,3,46]⟩,
   ⟨7,[0,1,8,43]⟩,
   ⟨2,[0,1,3,14]⟩,
   ⟨5,[0,3,156]⟩,
   ⟨38,[0,1,2,3,4]⟩,
   ⟨7,[0,2,396]⟩,
   ⟨3,[0,1,486]⟩,
   ⟨2,[0,632]⟩,
   ⟨10,[0,1,283]⟩,
   ⟨7,[0,3,4,74]⟩,
   ⟨2,[0,1,2,32]⟩,
   ⟨3,[0,1,2,83]⟩,
   ⟨3,[0,20,29]⟩,
   ⟨2,[0,2,3,42]⟩,
   ⟨11,[0,1,6,118]⟩,
   ⟨3,[0,1,348]⟩,
   ⟨3,[0,1,4,5]⟩,
   ⟨2,[0,23,77]⟩,
   ⟨3,[0,2,3,4,8]⟩,
   ⟨3,[0,474]⟩,
   ⟨3,[0,1,5,26]⟩,
   ⟨3,[0,3,4,16]⟩,
   ⟨2,[0,653]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done721 : Prefix digit 721 :=
  extend_run done673 tests721 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests769 : List Test :=
  [⟨3,[0,1,358]⟩,
   ⟨2,[0,568]⟩,
   ⟨5,[0,1,5,6,7]⟩,
   ⟨17,[0,1,5,17]⟩,
   ⟨2,[0,660]⟩,
   ⟨12,[0,1,3,4,5]⟩,
   ⟨3,[0,1,8,43]⟩,
   ⟨6,[0,1,374]⟩,
   ⟨7,[0,2,3,50]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨2,[0,592]⟩,
   ⟨3,[0,496]⟩,
   ⟨5,[0,8,239]⟩,
   ⟨5,[0,1,5,8]⟩,
   ⟨17,[0,2,472]⟩,
   ⟨3,[0,198]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨3,[0,1,543]⟩,
   ⟨5,[0,1,454]⟩,
   ⟨7,[0,2,3,45]⟩,
   ⟨2,[0,7,290]⟩,
   ⟨5,[0,1,3,4]⟩,
   ⟨2,[0,1,553]⟩,
   ⟨11,[0,1,2,3]⟩,
   ⟨7,[0,1,2,4,6]⟩,
   ⟨5,[0,1,3,4,5,6]⟩,
   ⟨3,[0,1,2,10,11]⟩,
   ⟨5,[0,5,356]⟩,
   ⟨5,[0,1,12]⟩,
   ⟨23,[0,1,2,3,30]⟩,
   ⟨2,[0,2,388]⟩,
   ⟨2,[0,42,60]⟩,
   ⟨5,[0,1,7,154]⟩,
   ⟨3,[0,1,18,57]⟩,
   ⟨17,[0,2,502]⟩,
   ⟨5,[0,703]⟩,
   ⟨2,[0,2,503]⟩,
   ⟨5,[0,1,569]⟩,
   ⟨3,[0,1,6,72]⟩,
   ⟨6,[0,2,506]⟩,
   ⟨2,[0,1,12,89]⟩,
   ⟨3,[0,1,14,32]⟩,
   ⟨5,[0,1,3,7]⟩,
   ⟨2,[0,1,7,162]⟩,
   ⟨2,[0,3,464]⟩,
   ⟨3,[0,4,122]⟩,
   ⟨7,[0,1,5,76]⟩,
   ⟨2,[0,12,208]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done769 : Prefix digit 769 :=
  extend_run done721 tests769 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests817 : List Test :=
  [⟨3,[0,2,3,84]⟩,
   ⟨19,[0,1,5,44]⟩,
   ⟨2,[0,642]⟩,
   ⟨2,[0,2,4,29]⟩,
   ⟨13,[0,1,4,15]⟩,
   ⟨23,[0,2,6,130]⟩,
   ⟨13,[0,1,2,3,7]⟩,
   ⟨10,[0,1,6,36]⟩,
   ⟨7,[0,2,289]⟩,
   ⟨6,[0,1,2,83]⟩,
   ⟨3,[0,1,2,6,54]⟩,
   ⟨2,[0,1,4,13,14]⟩,
   ⟨2,[0,3,490]⟩,
   ⟨5,[0,45,76]⟩,
   ⟨6,[0,1,3,4,5]⟩,
   ⟨2,[0,665]⟩,
   ⟨2,[0,3,398]⟩,
   ⟨5,[0,5,12,35]⟩,
   ⟨10,[0,1,2,389]⟩,
   ⟨6,[0,1,3,354]⟩,
   ⟨3,[0,1,2,7,16]⟩,
   ⟨5,[0,735]⟩,
   ⟨17,[0,1,3,7,20]⟩,
   ⟨10,[0,1,3,69]⟩,
   ⟨2,[0,2,5,121]⟩,
   ⟨3,[0,2,8,24]⟩,
   ⟨2,[0,23,160]⟩,
   ⟨7,[0,2,16,17]⟩,
   ⟨2,[0,1,2,259]⟩,
   ⟨3,[0,1,330]⟩,
   ⟨3,[0,1,647]⟩,
   ⟨6,[0,2,111]⟩,
   ⟨2,[0,2,579]⟩,
   ⟨3,[0,621]⟩,
   ⟨13,[0,1,2,4,6]⟩,
   ⟨5,[0,748]⟩,
   ⟨3,[0,1,2,4,13]⟩,
   ⟨3,[0,7,202]⟩,
   ⟨2,[0,1,2,4,10]⟩,
   ⟨11,[0,1,5,201]⟩,
   ⟨2,[0,3,272]⟩,
   ⟨13,[0,2,3,89]⟩,
   ⟨7,[0,1,3,245]⟩,
   ⟨2,[0,10,353]⟩,
   ⟨7,[0,768]⟩,
   ⟨3,[0,3,7,50]⟩,
   ⟨7,[0,1,7,9]⟩,
   ⟨2,[0,1,2,22,25]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done817 : Prefix digit 817 :=
  extend_run done769 tests817 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests865 : List Test :=
  [⟨13,[0,1,4,15]⟩,
   ⟨2,[0,1,2,5]⟩,
   ⟨2,[0,1,675]⟩,
   ⟨7,[0,1,8,9]⟩,
   ⟨5,[0,777]⟩,
   ⟨11,[0,1,2,3,4,29]⟩,
   ⟨11,[0,1,2,3,63]⟩,
   ⟨2,[0,2,4,9,12]⟩,
   ⟨19,[0,2,7,196]⟩,
   ⟨3,[0,2,8,9]⟩,
   ⟨5,[0,37,138]⟩,
   ⟨3,[0,557]⟩,
   ⟨2,[0,2,626]⟩,
   ⟨7,[0,30,171]⟩,
   ⟨3,[0,1,15,61]⟩,
   ⟨3,[0,2,434]⟩,
   ⟨2,[0,3,18,35]⟩,
   ⟨22,[0,2,10,151]⟩,
   ⟨7,[0,1,2,8,15]⟩,
   ⟨2,[0,4,523]⟩,
   ⟨11,[0,2,13,32]⟩,
   ⟨3,[0,1,11,85]⟩,
   ⟨2,[0,3,598]⟩,
   ⟨3,[0,1,2,23,29]⟩,
   ⟨2,[0,724]⟩,
   ⟨5,[0,1,3,4,5]⟩,
   ⟨7,[0,2,3,5,69]⟩,
   ⟨3,[0,1,3,8,11]⟩,
   ⟨2,[0,1,2,53]⟩,
   ⟨14,[0,1,4,5]⟩,
   ⟨3,[0,1,2,187]⟩,
   ⟨5,[0,790]⟩,
   ⟨2,[0,1,13,48]⟩,
   ⟨6,[0,1,2,353]⟩,
   ⟨13,[0,1,3,167]⟩,
   ⟨2,[0,15,226]⟩,
   ⟨6,[0,2,148]⟩,
   ⟨3,[0,1,2,7,116]⟩,
   ⟨11,[0,1,2,5,15]⟩,
   ⟨3,[0,611]⟩,
   ⟨2,[0,9,329]⟩,
   ⟨7,[0,1,2,4,5]⟩,
   ⟨3,[0,522]⟩,
   ⟨3,[0,2,3,5,8]⟩,
   ⟨18,[0,1,2,4,13]⟩,
   ⟨2,[0,1,28]⟩,
   ⟨2,[0,3,546]⟩,
   ⟨2,[0,1,2,17,31]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done865 : Prefix digit 865 :=
  extend_run done817 tests865 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests913 : List Test :=
  [⟨5,[0,4,255]⟩,
   ⟨10,[0,1,2,454]⟩,
   ⟨2,[0,2,5,242]⟩,
   ⟨13,[0,2,6,305]⟩,
   ⟨6,[0,1,2,3,4,29]⟩,
   ⟨2,[0,1,681]⟩,
   ⟨3,[0,1,3,7,20]⟩,
   ⟨5,[0,1,502]⟩,
   ⟨3,[0,1,2,3,26]⟩,
   ⟨3,[0,715]⟩,
   ⟨13,[0,2,704]⟩,
   ⟨5,[0,3,670]⟩,
   ⟨3,[0,3,205]⟩,
   ⟨5,[0,3,672]⟩,
   ⟨3,[0,13,226]⟩,
   ⟨6,[0,1,11,85]⟩,
   ⟨5,[0,1,13,134]⟩,
   ⟨6,[0,1,4,10,61]⟩,
   ⟨3,[0,1,2,3,104]⟩,
   ⟨2,[0,1,3,8,23]⟩,
   ⟨19,[0,1,3,6,141]⟩,
   ⟨6,[0,1,3,4]⟩,
   ⟨3,[0,1,2,599]⟩,
   ⟨2,[0,1,2,600]⟩,
   ⟨5,[0,1,3,187]⟩,
   ⟨7,[0,1,2,7,75]⟩,
   ⟨2,[0,18,286]⟩,
   ⟨3,[0,733]⟩,
   ⟨2,[0,791]⟩,
   ⟨6,[0,1,2,353]⟩,
   ⟨17,[0,2,718]⟩,
   ⟨5,[0,1,4,5,46]⟩,
   ⟨10,[0,1,2,9,81]⟩,
   ⟨2,[0,1,2,618]⟩,
   ⟨10,[0,1,3,4,18]⟩,
   ⟨10,[0,1,2,5,28]⟩,
   ⟨2,[0,1,21,221]⟩,
   ⟨6,[0,1,680]⟩,
   ⟨2,[0,2,663]⟩,
   ⟨3,[0,1,3,4,105]⟩,
   ⟨3,[0,1,2,3,4,6]⟩,
   ⟨31,[0,2,5,420]⟩,
   ⟨7,[0,1,2,4,13]⟩,
   ⟨2,[0,10,530]⟩,
   ⟨3,[0,751]⟩,
   ⟨23,[0,1,2,3]⟩,
   ⟨7,[0,1,3,428]⟩,
   ⟨6,[0,1,2,3,196]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done913 : Prefix digit 913 :=
  extend_run done865 tests913 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests961 : List Test :=
  [⟨2,[0,1,10,135]⟩,
   ⟨11,[0,1,2,6,20]⟩,
   ⟨3,[0,1,3,597]⟩,
   ⟨2,[0,2,37,59]⟩,
   ⟨5,[0,4,8,236]⟩,
   ⟨7,[0,1,2,10]⟩,
   ⟨3,[0,7,312]⟩,
   ⟨7,[0,1,2,4,7,11]⟩,
   ⟨14,[0,1,2,3,47]⟩,
   ⟨3,[0,708]⟩,
   ⟨2,[0,1,2,4,108]⟩,
   ⟨5,[0,1,223]⟩,
   ⟨2,[0,1,3,5,162]⟩,
   ⟨2,[0,1,4,17]⟩,
   ⟨2,[0,1,2,3,161]⟩,
   ⟨7,[0,1,565]⟩,
   ⟨6,[0,2,3,4,82]⟩,
   ⟨11,[0,1,2,71]⟩,
   ⟨2,[0,1,2,6,87]⟩,
   ⟨3,[0,1,6,534]⟩,
   ⟨2,[0,4,7,228]⟩,
   ⟨2,[0,2,4,5,99]⟩,
   ⟨2,[0,10,518]⟩,
   ⟨15,[0,1,3,31]⟩,
   ⟨6,[0,1,17,128]⟩,
   ⟨17,[0,1,2,3,4,7,11]⟩,
   ⟨3,[0,1,3,7,61]⟩,
   ⟨10,[0,1,2,3,4,6]⟩,
   ⟨7,[0,1,2,3,13,17]⟩,
   ⟨2,[0,1,837]⟩,
   ⟨3,[0,1,14,414]⟩,
   ⟨17,[0,1,4,11]⟩,
   ⟨2,[0,3,6,7,44]⟩,
   ⟨17,[0,1,2,5,49]⟩,
   ⟨14,[0,1,2,6,61]⟩,
   ⟨3,[0,3,4,128]⟩,
   ⟨2,[0,1,6,7,152]⟩,
   ⟨2,[0,3,7,332]⟩,
   ⟨2,[0,11,516]⟩,
   ⟨6,[0,1,3,6,189]⟩,
   ⟨2,[0,1,2,368]⟩,
   ⟨2,[0,6,706]⟩,
   ⟨3,[0,1,13,297]⟩,
   ⟨3,[0,1,765]⟩,
   ⟨3,[0,1,4,5,8,28]⟩,
   ⟨5,[0,1,5,144]⟩,
   ⟨2,[0,3,5,406]⟩,
   ⟨11,[0,1,3,5,162]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done961 : Prefix digit 961 :=
  extend_run done913 tests961 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1009 : List Test :=
  [⟨3,[0,1,2,5,250]⟩,
   ⟨3,[0,1,5,11,135]⟩,
   ⟨3,[0,1,3,44,61]⟩,
   ⟨2,[0,3,5,16,29]⟩,
   ⟨2,[0,1,2,31,64]⟩,
   ⟨2,[0,4,5,373]⟩,
   ⟨13,[0,1,2,3,161]⟩,
   ⟨11,[0,1,2,3,6,11]⟩,
   ⟨5,[0,1,3,27,35]⟩,
   ⟨2,[0,20,570]⟩,
   ⟨5,[0,8,23,122]⟩,
   ⟨6,[0,1,2,3,425]⟩,
   ⟨2,[0,26,429]⟩,
   ⟨2,[0,1,865]⟩,
   ⟨2,[0,17,18,71]⟩,
   ⟨2,[0,1,868]⟩,
   ⟨3,[0,2,3,596]⟩,
   ⟨7,[0,1,9,267]⟩,
   ⟨5,[0,1,825]⟩,
   ⟨2,[0,935]⟩,
   ⟨5,[0,1,3,421]⟩,
   ⟨6,[0,1,4,5,114]⟩,
   ⟨2,[0,1,2,3,13,17]⟩,
   ⟨5,[0,1,24,40]⟩,
   ⟨3,[0,3,347]⟩,
   ⟨3,[0,2,4,11,13]⟩,
   ⟨2,[0,36,508]⟩,
   ⟨3,[0,11,514]⟩,
   ⟨5,[0,4,6,19,33]⟩,
   ⟨2,[0,950]⟩,
   ⟨2,[0,7,46,97]⟩,
   ⟨2,[0,16,567]⟩,
   ⟨3,[0,13,424]⟩,
   ⟨14,[0,1,2,28,88]⟩,
   ⟨5,[0,1,697]⟩,
   ⟨2,[0,2,3,5,11,35]⟩,
   ⟨41,[0,1,2,3,6,11]⟩,
   ⟨3,[0,3,4,560]⟩,
   ⟨3,[0,1,2,6,81]⟩,
   ⟨3,[0,1,839]⟩,
   ⟨2,[0,1,3,31,157]⟩,
   ⟨5,[0,4,818]⟩,
   ⟨2,[0,2,21,60]⟩,
   ⟨3,[0,2,3,20,32]⟩,
   ⟨6,[0,3,8,36]⟩,
   ⟨3,[0,1,13,438]⟩,
   ⟨3,[0,309]⟩,
   ⟨2,[0,1,28,315]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1009 : Prefix digit 1009 :=
  extend_run done961 tests1009 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1057 : List Test :=
  [⟨2,[0,2,9,603]⟩,
   ⟨2,[0,1,764]⟩,
   ⟨3,[0,1,765]⟩,
   ⟨2,[0,985]⟩,
   ⟨2,[0,86,350]⟩,
   ⟨7,[0,3,4,8,260]⟩,
   ⟨15,[0,1,2,815]⟩,
   ⟨2,[0,1,2,3,5,307]⟩,
   ⟨2,[0,5,841]⟩,
   ⟨5,[0,1,5,197]⟩,
   ⟨3,[0,14,396]⟩,
   ⟨3,[0,35,47]⟩,
   ⟨10,[0,1,2,3,587]⟩,
   ⟨6,[0,1,2,3,4,13]⟩,
   ⟨3,[0,1,3,720]⟩,
   ⟨19,[0,1,2,12,50]⟩,
   ⟨3,[0,1,8,711]⟩,
   ⟨2,[0,1,2,9,11,24]⟩,
   ⟨2,[0,963]⟩,
   ⟨2,[0,1,13,416]⟩,
   ⟨3,[0,1,2,3,12,76]⟩,
   ⟨2,[0,1,12,432]⟩,
   ⟨2,[0,1,2,3,692]⟩,
   ⟨7,[0,2,3,595]⟩,
   ⟨11,[0,1,2,3,6,11]⟩,
   ⟨3,[0,2,4,691]⟩,
   ⟨6,[0,1,2,4,19,97]⟩,
   ⟨2,[0,1,765]⟩,
   ⟨7,[0,1,826]⟩,
   ⟨3,[0,11,22,100]⟩,
   ⟨47,[0,1,2,4,10,22]⟩,
   ⟨11,[0,1,834]⟩,
   ⟨2,[0,2,931]⟩,
   ⟨2,[0,6,56,221]⟩,
   ⟨2,[0,5,879]⟩,
   ⟨2,[0,2,903]⟩,
   ⟨19,[0,1,2,3,5,52]⟩,
   ⟨2,[0,2,936]⟩,
   ⟨3,[0,3,6,39]⟩,
   ⟨2,[0,4,6,602]⟩,
   ⟨2,[0,1,932]⟩,
   ⟨2,[0,2,50,440]⟩,
   ⟨3,[0,1,2,3,6,125]⟩,
   ⟨2,[0,3,5,8,279]⟩,
   ⟨14,[0,1,2,7,14,131]⟩,
   ⟨2,[0,9,849]⟩,
   ⟨3,[0,2,5,11,15]⟩,
   ⟨2,[0,1,2,3,7,392]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1057 : Prefix digit 1057 :=
  extend_run done1009 tests1057 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1105 : List Test :=
  [⟨10,[0,1,725]⟩,
   ⟨5,[0,1,762]⟩,
   ⟨13,[0,1,2,3,4,7,18]⟩,
   ⟨3,[0,2,3,4,212]⟩,
   ⟨5,[0,1,4,11,120]⟩,
   ⟨3,[0,1,3,887]⟩,
   ⟨2,[0,11,19,290]⟩,
   ⟨3,[0,2,4,34,81]⟩,
   ⟨3,[0,943]⟩,
   ⟨5,[0,63,688]⟩,
   ⟨2,[0,2,5,11,12,20]⟩,
   ⟨3,[0,2,11,44,45]⟩,
   ⟨2,[0,1,5,797]⟩,
   ⟨5,[0,8,890]⟩,
   ⟨5,[0,153,549]⟩,
   ⟨2,[0,2,63,489]⟩,
   ⟨3,[0,1,55,573]⟩,
   ⟨3,[0,1,19,721]⟩,
   ⟨2,[0,1,713]⟩,
   ⟨2,[0,2,9,17,247]⟩,
   ⟨2,[0,2,6,802]⟩,
   ⟨2,[0,3,23,628]⟩,
   ⟨3,[0,1,6,13,459]⟩,
   ⟨3,[0,961]⟩,
   ⟨3,[0,8,19,124]⟩,
   ⟨7,[0,2,21,317]⟩,
   ⟨2,[0,1,2,3,7,392]⟩,
   ⟨13,[0,2,4,9,528]⟩,
   ⟨2,[0,1,3,101,113]⟩,
   ⟨3,[0,4,8,395]⟩,
   ⟨3,[0,1,2,9,493]⟩,
   ⟨2,[0,1,18,22,218]⟩,
   ⟨2,[0,2,3,5,13,121]⟩,
   ⟨3,[0,3,4,5,331]⟩,
   ⟨3,[0,1,4,917]⟩,
   ⟨2,[0,1,4,864]⟩,
   ⟨2,[0,4,933]⟩,
   ⟨33,[0,1,2,3,561]⟩,
   ⟨2,[0,24,857]⟩,
   ⟨2,[0,1,4,138,199]⟩,
   ⟨2,[0,2,13,664]⟩,
   ⟨6,[0,1,2,972]⟩,
   ⟨3,[0,3,109,128]⟩,
   ⟨3,[0,1,4,9,556]⟩,
   ⟨2,[0,5,9,776]⟩,
   ⟨47,[0,1,2,3,4,17,39]⟩,
   ⟨2,[0,60,795]⟩,
   ⟨10,[0,1,3,6,412]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1105 : Prefix digit 1105 :=
  extend_run done1057 tests1105 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1153 : List Test :=
  [⟨2,[0,1,2,43,316]⟩,
   ⟨2,[0,1,11,16,463]⟩,
   ⟨2,[0,28,831]⟩,
   ⟨5,[0,20,906]⟩,
   ⟨2,[0,1,3,4,39,217]⟩,
   ⟨6,[0,1,2,3,33,201]⟩,
   ⟨3,[0,1047]⟩,
   ⟨2,[0,5,9,313]⟩,
   ⟨2,[0,1,2,3,4,467]⟩,
   ⟨12,[0,1,2,16,33,106]⟩,
   ⟨2,[0,4,20,738]⟩,
   ⟨6,[0,1,2,3,511]⟩,
   ⟨11,[0,1,7,25,430]⟩,
   ⟨3,[0,12,16,466]⟩,
   ⟨6,[0,2,4,5,495]⟩,
   ⟨5,[0,24,908]⟩,
   ⟨14,[0,1,2,4,20,145]⟩,
   ⟨2,[0,1,2,972]⟩,
   ⟨3,[0,1,4,7,63,89]⟩,
   ⟨7,[0,6,1006]⟩,
   ⟨13,[0,1,2,3,4,17,39]⟩,
   ⟨31,[0,2,1053]⟩,
   ⟨17,[0,1,2,3,651]⟩,
   ⟨34,[0,1,2,4,437]⟩,
   ⟨3,[0,1,3,999]⟩,
   ⟨11,[0,1,2,5,8,38]⟩,
   ⟨6,[0,1,2,3,926]⟩,
   ⟨10,[0,1,3,50,343]⟩,
   ⟨2,[0,1,15,690]⟩,
   ⟨2,[0,1,2,3,4,467]⟩,
   ⟨6,[0,4,22,485]⟩,
   ⟨3,[0,1,16,63,301]⟩,
   ⟨3,[0,1,4,14,755]⟩,
   ⟨6,[0,1,2,3,4,785]⟩,
   ⟨3,[0,1,3,1023]⟩,
   ⟨7,[0,2,3,10,15,120]⟩,
   ⟨2,[0,133,823]⟩,
   ⟨2,[0,2,180,656]⟩,
   ⟨3,[0,1,3,5,6,29,34]⟩,
   ⟨2,[0,1,8,28,32,49]⟩,
   ⟨2,[0,1,116,771]⟩,
   ⟨2,[0,13,1002]⟩,
   ⟨3,[0,2,16,809]⟩,
   ⟨2,[0,1,1087]⟩,
   ⟨2,[0,1,5,9,813]⟩,
   ⟨13,[0,1,12,16,25,42]⟩,
   ⟨17,[0,1,4,975]⟩,
   ⟨2,[0,1,16,63,301]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1153 : Prefix digit 1153 :=
  extend_run done1105 tests1153 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1201 : List Test :=
  [⟨5,[0,1,11,38,163]⟩,
   ⟨3,[0,1,5,55,639]⟩,
   ⟨3,[0,1,8,40,469]⟩,
   ⟨2,[0,1,402,479]⟩,
   ⟨10,[0,1,2,3,6,7,9,38]⟩,
   ⟨5,[0,1,3,4,10,35,66]⟩,
   ⟨3,[0,1,48,793]⟩,
   ⟨3,[0,8,92,262]⟩,
   ⟨5,[0,1141]⟩,
   ⟨17,[0,1,2,36,375]⟩,
   ⟨7,[0,1,2,3,4,774]⟩,
   ⟨2,[0,1,3,987]⟩,
   ⟨21,[0,1,184,550]⟩,
   ⟨3,[0,1,4,1051]⟩,
   ⟨2,[0,11,244,372]⟩,
   ⟨5,[0,1,4,20,34]⟩,
   ⟨2,[0,2,8,976]⟩,
   ⟨5,[0,14,268,444]⟩,
   ⟨6,[0,1,2,1062]⟩,
   ⟨2,[0,6,15,698]⟩,
   ⟨2,[0,2,3,105,584]⟩,
   ⟨2,[0,2,3,5,949]⟩,
   ⟨2,[0,7,22,828]⟩,
   ⟨2,[0,2,3,14,65,138]⟩,
   ⟨14,[0,1,4,20,686]⟩,
   ⟨11,[0,1,2,898]⟩,
   ⟨2,[0,2,18,761]⟩,
   ⟨7,[0,1,3,4,10,35,66]⟩,
   ⟨5,[0,1,40,526]⟩,
   ⟨34,[0,1,4,17,527]⟩,
   ⟨3,[0,1,3,1020]⟩,
   ⟨29,[0,1,6,19,645]⟩,
   ⟨17,[0,1,2,56,251]⟩,
   ⟨2,[0,304,819]⟩,
   ⟨3,[0,4,5,115,451]⟩,
   ⟨3,[0,4,247,472]⟩,
   ⟨5,[0,1,4,11,85,125]⟩,
   ⟨7,[0,1,181,532]⟩,
   ⟨5,[0,1174]⟩,
   ⟨3,[0,1,2,4,5,12,17,63]⟩,
   ⟨5,[0,1,23,942]⟩,
   ⟨5,[0,1179]⟩,
   ⟨5,[0,1,24,830]⟩,
   ⟨3,[0,2,7,323]⟩,
   ⟨2,[0,616,729]⟩,
   ⟨2,[0,1,1159]⟩,
   ⟨5,[0,12,413,481]⟩,
   ⟨12,[0,2,3,4,945]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1201 : Prefix digit 1201 :=
  extend_run done1153 tests1201 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1249 : List Test :=
  [⟨2,[0,1,501,731]⟩,
   ⟨2,[0,1,2,3,4,8,100]⟩,
   ⟨3,[0,3,4,5,13,186]⟩,
   ⟨5,[0,1,3,6,851]⟩,
   ⟨2,[0,2,56,821]⟩,
   ⟨2,[0,521,827]⟩,
   ⟨5,[0,1194]⟩,
   ⟨5,[0,1,3,4,5,753]⟩,
   ⟨3,[0,1,1169]⟩,
   ⟨14,[0,1,4,1017]⟩,
   ⟨3,[0,1,1170]⟩,
   ⟨3,[0,1,2,8,1040]⟩,
   ⟨19,[0,1,2,3,4,12,30]⟩,
   ⟨2,[0,1,140,922]⟩,
   ⟨5,[0,4,5,1079]⟩,
   ⟨2,[0,6,15,264,302]⟩,
   ⟨3,[0,48,939]⟩,
   ⟨3,[0,5,212,668]⟩,
   ⟨3,[0,93,984]⟩,
   ⟨2,[0,2,3,11,1000]⟩,
   ⟨3,[0,1,12,115,644]⟩,
   ⟨5,[0,20,100,800]⟩,
   ⟨6,[0,2,16,1001]⟩,
   ⟨2,[0,2,3,5,54,320]⟩,
   ⟨7,[0,5,58,970]⟩,
   ⟨2,[0,1,1191]⟩,
   ⟨19,[0,2,4,450,619]⟩,
   ⟨2,[0,1,552,808]⟩,
   ⟨2,[0,2,3,310,749]⟩,
   ⟨7,[0,15,1129]⟩,
   ⟨11,[0,1,2,1130]⟩,
   ⟨68,[0,1,2,3,4,756]⟩,
   ⟨3,[0,1,4,132,806]⟩,
   ⟨11,[0,1,2,349,840]⟩,
   ⟨31,[0,1,2,3,4,16,115]⟩,
   ⟨5,[0,1224]⟩,
   ⟨2,[0,1211]⟩,
   ⟨13,[0,1,2,6,233,531]⟩,
   ⟨17,[0,1,4,5,7,34,38]⟩,
   ⟨3,[0,2,3,4,1003]⟩,
   ⟨7,[0,2,1198]⟩,
   ⟨3,[0,2,308,859]⟩,
   ⟨14,[0,1,2,21,736]⟩,
   ⟨2,[0,1,3,5,10,17,24,98]⟩,
   ⟨5,[0,36,1124]⟩,
   ⟨5,[0,3,6,9,18,574]⟩,
   ⟨6,[0,1,9,16,190,283]⟩,
   ⟨3,[0,60,1071]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1249 : Prefix digit 1249 :=
  extend_run done1201 tests1249 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1297 : List Test :=
  [⟨13,[0,1,2,3,4,16,115]⟩,
   ⟨3,[0,1,2,77,97,346]⟩,
   ⟨19,[0,1,2,3,5,992]⟩,
   ⟨34,[0,1,2,4,8,15,26,29]⟩,
   ⟨3,[0,1,4,242,885]⟩,
   ⟨11,[0,1,3,20,893]⟩,
   ⟨2,[0,72,366,625]⟩,
   ⟨22,[0,2,4,23,1021]⟩,
   ⟨3,[0,3,4,10,888]⟩,
   ⟨5,[0,1,4,35,65,251]⟩,
   ⟨2,[0,2,3,4,7,225,285]⟩,
   ⟨43,[0,1,3,4,6,9,613]⟩,
   ⟨6,[0,1,2,4,1085]⟩,
   ⟨3,[0,1,2,3,7,1012]⟩,
   ⟨20,[0,1,7,8,68,135]⟩,
   ⟨11,[0,1,2,4,5,13,909]⟩,
   ⟨3,[0,1,3,5,11,1018]⟩,
   ⟨2,[0,1,2,3,5,962]⟩,
   ⟨3,[0,2,14,306,541]⟩,
   ⟨17,[0,1,2,8,1043]⟩,
   ⟨2,[0,752,860]⟩,
   ⟨5,[0,3,604,741]⟩,
   ⟨2,[0,2,1216]⟩,
   ⟨2,[0,1,1226]⟩,
   ⟨13,[0,1,4,996]⟩,
   ⟨2,[0,1,1228]⟩,
   ⟨5,[0,1,7,8,68,135]⟩,
   ⟨6,[0,1,3,4,1126]⟩,
   ⟨2,[0,6,7,1144]⟩,
   ⟨14,[0,1,1218]⟩,
   ⟨5,[0,1,169,631]⟩,
   ⟨14,[0,1,2,3,4,6,13,650]⟩,
   ⟨3,[0,1,5,149,200,225]⟩,
   ⟨2,[0,1,38,1133]⟩,
   ⟨6,[0,1,2,129,334,337]⟩,
   ⟨6,[0,3,4,20,982]⟩,
   ⟨2,[0,16,62,157,473]⟩,
   ⟨2,[0,2,234,359,519]⟩,
   ⟨19,[0,2,5,393,833]⟩,
   ⟨6,[0,1,3,542,914]⟩,
   ⟨5,[0,7,50,1117]⟩,
   ⟨3,[0,1269]⟩,
   ⟨5,[0,431,1105]⟩,
   ⟨3,[0,36,391,812]⟩,
   ⟨2,[0,37,1190]⟩,
   ⟨5,[0,1,8,40,1070]⟩,
   ⟨3,[0,2,7,9,22,30,575]⟩,
   ⟨7,[0,1,11,37,1007]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1297 : Prefix digit 1297 :=
  extend_run done1249 tests1297 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1345 : List Test :=
  [⟨3,[0,2,3,1199]⟩,
   ⟨3,[0,4,39,55,740]⟩,
   ⟨17,[0,1,2,3,4,7,11]⟩,
   ⟨13,[0,1,2,3,4,7,920]⟩,
   ⟨5,[0,4,6,1154]⟩,
   ⟨2,[0,544,1092]⟩,
   ⟨2,[0,1,19,28,1027]⟩,
   ⟨2,[0,1,8,365,1014]⟩,
   ⟨2,[0,5,7,547,875]⟩,
   ⟨2,[0,1,2,3,4,8,62,399]⟩,
   ⟨10,[0,1,11,37,1007]⟩,
   ⟨5,[0,1,3,7,78,80,222]⟩,
   ⟨2,[0,6,1255]⟩,
   ⟨13,[0,1,1287]⟩,
   ⟨2,[0,1,8,10,17,56,699]⟩,
   ⟨3,[0,11,14,144,848]⟩,
   ⟨2,[0,1,5,11,27,1065]⟩,
   ⟨6,[0,1,4,8,23,122,754]⟩,
   ⟨5,[0,1,3,4,1196]⟩,
   ⟨5,[0,1,855,866]⟩,
   ⟨2,[0,7,20,239,928]⟩,
   ⟨5,[0,4,5,29,1146]⟩,
   ⟨2,[0,2,5,12,76,96,591]⟩,
   ⟨15,[0,1,6,7,272,892]⟩,
   ⟨7,[0,1,2,683,746]⟩,
   ⟨5,[0,1,6,17,40,1038]⟩,
   ⟨13,[0,2,54,315,902]⟩,
   ⟨3,[0,2,3,4,10,26,919]⟩,
   ⟨2,[0,1,2,18,1212]⟩,
   ⟨14,[0,1,5,8,14,1120]⟩,
   ⟨2,[0,11,1285]⟩,
   ⟨11,[0,1,2,683,746]⟩,
   ⟨19,[0,1,4,250,1041]⟩,
   ⟨2,[0,2,19,35,86,895]⟩,
   ⟨13,[0,1,16,1274]⟩,
   ⟨6,[0,2,3,12,23,287,784]⟩,
   ⟨3,[0,2,3,4,1172]⟩,
   ⟨7,[0,1,2,3,5,1183]⟩,
   ⟨3,[0,407,1197]⟩,
   ⟨6,[0,1,2,4,55,657,695]⟩,
   ⟨2,[0,1,2,3,1278]⟩,
   ⟨7,[0,1,12,775,924]⟩,
   ⟨2,[0,1,2,673,1075]⟩,
   ⟨5,[0,1,3,4,10,1167]⟩,
   ⟨6,[0,1,2,4,5,45,1109]⟩,
   ⟨6,[0,1,2,44,282,1091]⟩,
   ⟨13,[0,1,3,4,8,105,1052]⟩,
   ⟨11,[0,3,7,766,1073]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1345 : Prefix digit 1345 :=
  extend_run done1297 tests1345 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1393 : List Test :=
  [⟨5,[0,1,19,29,41,1108]⟩,
   ⟨6,[0,2,63,162,1099]⟩,
   ⟨2,[0,46,881,993]⟩,
   ⟨14,[0,1,2,4,24,1160]⟩,
   ⟨13,[0,2,11,1304]⟩,
   ⟨11,[0,1,36,45,1116]⟩,
   ⟨2,[0,1,1330]⟩,
   ⟨29,[0,1,3,4,1250]⟩,
   ⟨2,[0,2,18,25,1238]⟩,
   ⟨2,[0,1,2,3,1306]⟩,
   ⟨5,[0,37,901,1078]⟩,
   ⟨14,[0,1,2,20,615,1057]⟩,
   ⟨2,[0,1,585,1241]⟩,
   ⟨10,[0,1,2,1339]⟩,
   ⟨2,[0,1,112,249,1185]⟩,
   ⟨23,[0,1,2,4,17,437,946]⟩,
   ⟨3,[0,1,1088,1095]⟩,
   ⟨3,[0,1,13,1008,1044]⟩,
   ⟨7,[0,1,798,1173]⟩,
   ⟨142,[0,1,2,4,17,437,946]⟩,
   ⟨2,[0,1,2,3,59,303,357]⟩,
   ⟨2,[0,1362]⟩,
   ⟨3,[0,2,4,11,12,249,410,455]⟩,
   ⟨2,[0,1,3,1322]⟩,
   ⟨13,[0,2,15,33,1295]⟩,
   ⟨26,[0,1,3,1322]⟩,
   ⟨5,[0,80,1338]⟩,
   ⟨6,[0,1,3,4,10,1317]⟩,
   ⟨2,[0,1,2,4,28,37,447,1048]⟩,
   ⟨10,[0,2,3,5,90,350,1145]⟩,
   ⟨6,[0,1,3,4,1347]⟩,
   ⟨3,[0,1,2,1050,1139]⟩,
   ⟨37,[0,1,2,3,4,5,10,12,17,35,66,193]⟩,
   ⟨21,[0,1,2,891,1164]⟩,
   ⟨2,[0,1,862,1288]⟩,
   ⟨3,[0,3,5,26,641,1204]⟩,
   ⟨7,[0,1,2,5,811,1221]⟩,
   ⟨3,[0,1,2,1150,1176]⟩,
   ⟨2,[0,232,298,1308]⟩,
   ⟨11,[0,2,6,1374]⟩,
   ⟨3,[0,2,4,135,685,1175]⟩,
   ⟨19,[0,1,3,10,1331]⟩,
   ⟨7,[0,1,2,3,4,19,22,296,1101]⟩,
   ⟨2,[0,1,3,293,1336]⟩,
   ⟨13,[0,1,874,1316]⟩,
   ⟨2,[0,1,2,3,10,95,1332]⟩,
   ⟨3,[0,1,1384]⟩,
   ⟨5,[0,8,677,959,1151]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1393 : Prefix digit 1393 :=
  extend_run done1345 tests1393 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1421 : List Test :=
  [⟨6,[0,2,6,18,472,988,1069]⟩,
   ⟨17,[0,1,2,14,1376]⟩,
   ⟨2,[0,1,2,3,1181,1257]⟩,
   ⟨3,[0,1,2,3,4,214,1353]⟩,
   ⟨7,[0,3,594,1380]⟩,
   ⟨31,[0,1,2,3,4,5,7,11,17,97,173,994]⟩,
   ⟨2,[0,1,2,38,956,1081,1140]⟩,
   ⟨3,[0,2,1019,1149,1193]⟩,
   ⟨5,[0,1,4,11,63,172,872,1237]⟩,
   ⟨3,[0,2,3,6,72,1389]⟩,
   ⟨3,[0,1271,1361]⟩,
   ⟨11,[0,35,65,758,1381]⟩,
   ⟨7,[0,1,2,3,14,25,1283,1289]⟩,
   ⟨2,[0,8,95,1400]⟩,
   ⟨2,[0,1,4,11,991,1074,1277]⟩,
   ⟨23,[0,1,2,3,7,327,507,980,1273]⟩,
   ⟨6,[0,1,20,41,609,916,1351]⟩,
   ⟨13,[0,1,2,4,1297,1342]⟩,
   ⟨5,[0,3,4,105,157,578,1171,1186]⟩,
   ⟨29,[0,1,2,3,4,17,646,1391]⟩,
   ⟨5,[0,1,3,4,12,29,57,1077,1354]⟩,
   ⟨23,[0,1,3,4,10,1270,1357]⟩,
   ⟨2,[0,2,3,856,1406]⟩,
   ⟨11,[0,1,3,8,18,23,96,122,590,882,1359]⟩,
   ⟨26,[0,1,2,3,6,461,843,1066,1379]⟩,
   ⟨13,[0,1,2,1415]⟩,
   ⟨5,[0,1,4,6,1156,1335,1383]⟩,
   ⟨22,[0,2,5,6,224,1265,1302,1363]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1421 : Prefix digit 1421 :=
  extend_run done1393 tests1421 (by decide +kernel)

def atIndex (i : ℕ) : ℕ := if i < 1421 then digit i else 2

theorem atIndex_prime (i : ℕ) : (atIndex i).Prime := by
  unfold atIndex
  split_ifs with h
  · exact done1421 i h
  exact Nat.prime_two

end A162657.Eleven.JointPrimes

/-!
# Index map for ElevenPrimes

The local numbering is used by the packed multipliers. Primality
follows from the common table for every index.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.Primes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private def block (j : ℕ) : ℕ × ℕ :=
  if j < 4 then
    if j < 2 then
      if j < 1 then
        (13,0x27693b89de4f027893c89e64f427a93d89ee4f827c93e89f64fc27e93f89fe5002809408a065042829418a0e5082849428a1650c2869438a1e5102889448a2651428a9458a2e51828c9468a3651c28e9478a3e5202909488a465242929498a4e52829494a8a5652c29694b8a5e53029894c8a6653429a94d8a6e53829c94e8a7653c29e94f8a7e5402a09508a865442a29518a8e5482a49528a9654c2a69538a9e5502a89548aa65542aa9558aae5582ac9568ab655c2ae9578abe5602b09588ac65642b29598ace5682b495a8ad656c2b695b8ade5702b895c8ae65742ba95d8aee5782bc95e8af657c2be95f8afe5802c09608b065842c29618b0e5882c49628b1658c)
      else
        (13,0x226913889e45022891488a645422a91588ae45822c91688b645c22e91788be46023091888c646423291988ce46823491a88d646c23691b88de47023891c88e647423a91d88ee47823c91e88f647c23e91f88fe4802409208906484242921890e488244922891648c246923891e490248924892649424a925892e49824c926893649c24e927893e4a025092889464a4252929894e4a825492a89564ac25692b895e4b025892c89664b425a92d896e4b825c92e89764bc25e92f897e4c026093089864c4262931898e4c826493289964cc266933899e4d026893489a64d426a93589ae4d826c93689b64dc26e93789be4e027093889c64e427293989ce4e827493a89d64ec)
    else
      if j < 3 then
        (13,0x1d68eb875e3b01d88ec87663b41da8ed876e3b81dc8ee87763bc1de8ef877e3c01e08f087863c41e28f1878e3c81e48f287963cc1e68f3879e3d01e88f487a63d41ea8f587ae3d81ec8f687b63dc1ee8f787be3e01f08f887c63e41f28f987ce3e81f48fa87d63ec1f68fb87de3f01f88fc87e63f41fa8fd87ee3f81fc8fe87f63fc1fe8ff87fe4002009008806404202901880e408204902881640c206903881e410208904882641420a905882e41820c906883641c20e907883e4202109088846424212909884e42821490a885642c21690b885e43021890c886643421a90d886e43821c90e887643c21e90f887e4402209108886444222911888e448224912889644c)
      else
        (13,0x1868c3861e3101888c4862631418a8c5862e31818c8c6863631c18e8c7863e3201908c886463241928c9864e3281948ca865632c1968cb865e3301988cc866633419a8cd866e33819c8ce867633c19e8cf867e3401a08d086863441a28d1868e3481a48d2869634c1a68d3869e3501a88d486a63541aa8d586ae3581ac8d686b635c1ae8d786be3601b08d886c63641b28d986ce3681b48da86d636c1b68db86de3701b88dc86e63741ba8dd86ee3781bc8de86f637c1be8df86fe3801c08e087063841c28e1870e3881c48e2871638c1c68e3871e3901c88e487263941ca8e5872e3981cc8e6873639c1ce8e7873e3a01d08e887463a41d28e9874e3a81d48ea87563ac)
  else
    if j < 6 then
      if j < 5 then
        (13,0x13689b84de27013889c84e627413a89d84ee27813c89e84f627c13e89f84fe2801408a085062841428a1850e2881448a2851628c1468a3851e2901488a4852629414a8a5852e29814c8a6853629c14e8a7853e2a01508a885462a41528a9854e2a81548aa85562ac1568ab855e2b01588ac85662b415a8ad856e2b815c8ae85762bc15e8af857e2c01608b085862c41628b1858e2c81648b285962cc1668b3859e2d01688b485a62d416a8b585ae2d816c8b685b62dc16e8b785be2e01708b885c62e41728b985ce2e81748ba85d62ec1768bb85de2f01788bc85e62f417a8bd85ee2f817c8be85f62fc17e8bf85fe3001808c086063041828c1860e3081848c2861630c)
      else
        (13,0xe6873839e1d00e887483a61d40ea87583ae1d80ec87683b61dc0ee87783be1e00f087883c61e40f287983ce1e80f487a83d61ec0f687b83de1f00f887c83e61f40fa87d83ee1f80fc87e83f61fc0fe87f83fe2001008808406204102881840e208104882841620c106883841e210108884842621410a885842e21810c886843621c10e887843e2201108888446224112889844e22811488a845622c11688b845e23011888c846623411a88d846e23811c88e847623c11e88f847e2401208908486244122891848e248124892849624c126893849e25012889484a625412a89584ae25812c89684b625c12e89784be26013089884c626413289984ce26813489a84d626c)
    else
      if j < 7 then
        (13,0x9684b825e13009884c826613409a84d826e13809c84e827613c09e84f827e1400a085082861440a2851828e1480a4852829614c0a6853829e1500a885482a61540aa85582ae1580ac85682b615c0ae85782be1600b085882c61640b285982ce1680b485a82d616c0b685b82de1700b885c82e61740ba85d82ee1780bc85e82f617c0be85f82fe1800c086083061840c2861830e1880c4862831618c0c6863831e1900c886483261940ca865832e1980cc866833619c0ce867833e1a00d086883461a40d2869834e1a80d486a83561ac0d686b835e1b00d886c83661b40da86d836e1b80dc86e83761bc0de86f837e1c00e087083861c40e2871838e1c80e487283961cc)
      else
        if j < 8 then
          (13,0x43822011208a045823011a08e0478240122092049825012a09604b826013209a04d827013a09e04f82801420a2051829414c0a705402a41540ab05602b415c0af05802c41640b305a02d416c0b805c82e81760bc05e82f817e0c006083081860c4062831818e0c806483281960cc066833819e0d006883481a60d406a83581b00d906d036c1b80dd06f037c1c00e1071038c1c80e5073039c1d00e907503ac1d80ed07703bc1e00f107903cc1e80f507b03dc1f20fa07d83f01fa0fe07f8400202102081841020a106084042421410b086043421c10f088044422411308a045422c11708c046823611c08e847823e1200908488246124092849824e12809484a825612c)
        else
          (13,0x2002001801000a006003802001200a005803001a00e0078040022012009805002a01600b806003201a00d807003a01e00f8080042022011809004a02601380a005202a01580b005a02e01780c006203201980d006a03601b80e007203a01d80f007a03e01f8100082042021811008a046023812009204a025813009a04e02781400a205202981500aa05602b81600b205a02d81700ba05e02f81800c206203181900ca06603381a00d206a03581b00da06e03781c00e207203981d00ea07603b81e00f207a03d81f00fa07e03f8200102082041821010a086)

private def offset (i : ℕ) : ℕ :=
  let p := block (i/160)
  (p.2 >>> (p.1 * (i%160))) % 2^p.1

def atIndex (i : ℕ) : ℕ := JointPrimes.atIndex (offset i)

theorem atIndex_prime (i : ℕ) : (atIndex i).Prime :=
  JointPrimes.atIndex_prime _

end A162657.Eleven.Primes

/-!
# Checking uniform corrections at 11

A multiplier is reconstructed from certified primes. There are two types of
correction. The first type forces a period on any remaining obstruction.
The second works in one of the two directions for a fixed exceptional prime.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven
open Finset ArithmeticFunction

structure Aux where
  m : ℕ
  w : ℕ

/-- A digit carries an 11-bit prime index and a 9-bit exponent. -/
def unpack : ℕ → ℕ → Aux
  | 0, _ => ⟨1,1⟩
  | k+1, y =>
    if y = 0 then ⟨1,1⟩ else
    let v := unpack k (y >>> 20)
    let p := Primes.atIndex (y%2048)
    let e := (y >>> 11)%512
    if Nat.Coprime (p^e) v.m then
      ⟨p^e*v.m,((p^(e+1)-1)/(p-1))*v.w⟩
    else v

theorem sound (k y : ℕ) :
    0 < (unpack k y).m ∧ sigma 1 (unpack k y).m = (unpack k y).w := by
  have base : 0 < (1:ℕ) ∧ sigma 1 1 = 1 := ⟨one_pos,isMultiplicative_sigma.map_one⟩
  induction k generalizing y with
  | zero => exact base
  | succ k ih =>
    rw [unpack]
    dsimp only
    split_ifs with hz h
    · exact base
    · obtain ⟨hm,hw⟩ := ih (y >>> 20)
      have hp := Primes.atIndex_prime (y%2048)
      exact ⟨mul_pos (pow_pos hp.pos _) hm,by
        dsimp only
        rw [isMultiplicative_sigma.map_mul_of_coprime h,sigma_one_apply_prime_pow hp,
          Nat.geomSum_eq hp.two_le,hw]⟩
    · exact ih _

def clash (q X : ℕ) : Prop :=
  Nat.Prime q ∧ 11 ≠ q ∧ q ∣ (∑ i ∈ range X,(11:ℕ)^i) ∧ Pair.Blocked 11 q X

def Forces (g s E : ℕ) : Prop :=
  ∀ {q X : ℕ}, clash q X → g ∣ X+s → q ∣ E

/-- The exceptional product need only include the part of the divisor
sum away from 11, together with the short geometric sum. If q divides
the multiplier then it already divides one of these two factors. -/
theorem force {g s E : ℕ} (y : ℕ)
    (ok : let z := unpack 256 y
          Nat.Coprime 11 z.m ∧ 11^s ∣ z.w ∧ Nat.Coprime 11 (z.w/11^s) ∧
          z.m ∣ (11^g-1)/10*z.w ∧ (z.w/11^s)*((11^s-1)/10) ∣ E) :
    Forces g s E := by
  let z := unpack 256 y
  have hp : Nat.Prime 11 := by decide
  have hz : 0 < z.m ∧ sigma 1 z.m = z.w := sound _ _
  obtain ⟨cz,dh,cw,paid,adm⟩ := ok
  let W := z.w/11^s
  have wt : sigma 1 z.m = 11^s*W := hz.2.trans (Nat.mul_div_cancel' dh).symm
  have pay : z.m ∣ (∑ i ∈ range g,(11:ℕ)^i)*sigma 1 z.m := by
    rw [hz.2,Nat.geomSum_eq hp.two_le]
    exact paid
  have fd : W*(∑ i ∈ range s,(11:ℕ)^i) ∣ E := by
    rw [Nat.geomSum_eq hp.two_le]
    exact adm
  have rule : Pair.Shift 11 g s (z.m*E) :=
    ⟨z.m,W,hz.1,cz,wt,cw,pay,by rw [mul_assoc]; exact mul_dvd_mul (dvd_refl _) fd⟩
  rintro q X ⟨hq,hne,hx,block⟩ hd
  rcases hq.dvd_mul.mp (block rule hd) with div | div
  · rcases hq.dvd_mul.mp (div.trans pay) with hg | hu
    · have e := hg.trans (geom_multiple (q:=11) hd)
      rw [add_comm X s,geom_block,Nat.dvd_add_left (hx.mul_left _)] at e
      exact (e.mul_left W).trans fd
    · rw [wt] at hu
      have ht := ((Nat.coprime_primes hq hp).mpr hne.symm).pow_right s
      exact ((ht.dvd_of_dvd_mul_left hu).mul_right _).trans fd
  · exact div

/-- A correction funded by the geometric sum at the other prime. -/
def Good (p q d s y : ℕ) : Prop :=
  let z := unpack 256 y
  Nat.Coprime (p*q) z.m ∧ p^s ∣ z.w ∧ Nat.Coprime (p*q) (z.w/p^s) ∧
    ¬q ∣ (p^s-1)/(p-1) ∧ z.m ∣ (q^d-1)/(q-1)*z.w

instance (p q d s y : ℕ) : Decidable (Good p q d s y) := by
  unfold Good
  infer_instance

theorem good_use {p q d s y : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ok : Good p q d s y) (a b : ℕ) (hd : d ∣ b+1) :
    Realized (p^a*q^b) := by
  let z := unpack 256 y
  obtain ⟨hz,hw⟩ : 0 < z.m ∧ sigma 1 z.m = z.w := sound _ _
  obtain ⟨hc,ht,cu,hs,paid⟩ := ok
  refine rescue (s:=s) (w:=z.w/p^s) hp hq hne hz hc (hw.trans (Nat.mul_div_cancel' ht).symm)
    cu ?_ ?_
  · rwa [Nat.geomSum_eq hp.two_le]
  · rw [hw]
    rw [← Nat.geomSum_eq hq.two_le] at paid
    exact paid.trans (mul_dvd_mul (geom_multiple hd) (dvd_refl _))

structure Case where
  q : ℕ
  K : ℕ
  d : ℕ
  s : ℕ
  u : ℕ
  z : ℕ

def Case.Valid (risk : ℕ → ℕ) (a : Case) : Prop :=
  a.K ∈ ([12,60,420,2520,27720] : List ℕ) ∧ ¬a.q ∣ risk a.K ∧
  0 < a.d ∧ 11 ∣ (a.q^a.d-1)/(a.q-1) ∧
  (∀ j : Fin a.d, j.val ≠ 0 → ¬11 ∣ (a.q^j.val-1)/(a.q-1)) ∧
  Good 11 a.q a.d a.s a.u ∧ Good a.q 11 a.K 1 a.z

instance (risk : ℕ → ℕ) (a : Case) : Decidable (a.Valid risk) := by
  unfold Case.Valid
  infer_instance

def SoundRisk (risk : ℕ → ℕ) : Prop :=
  ∀ {q X K : ℕ}, clash q X → K ∈ ([12,60,420,2520,27720] : List ℕ) →
    ¬q ∣ risk K → K ∣ X

theorem use_case {risk : ℕ → ℕ} (soundRisk : SoundRisk risk) (r : Case) (ok : r.Valid risk)
    (hq : Nat.Prime r.q) (hne : 11 ≠ r.q) (a b : ℕ) : Realized (11^a*r.q^b) := by
  have hp : Nat.Prime 11 := by decide
  obtain ⟨hk,hr,hd,h₁,h₂,fwd,back⟩ := ok
  by_contra bad
  obtain ⟨t,hx,block,ht⟩ := Pair.obstruction hp hq hne bad
  have dv := soundRisk ⟨hq,hne,hx,block⟩ hk hr
  cases t with
  | zero =>
    rw [add_zero] at dv
    exact bad (by rw [mul_comm]; exact good_use hq hp hne.symm back b a dv)
  | succ t =>
    exact bad (good_use hp hq hne fwd a b
      (period_divisor hq hd h₁ h₂ (ht (Nat.succ_pos _))))

end A162657.Eleven

/-!
# Necessary congruences at 11

An obstruction must have X divisible by 420 unless q divides one of the
listed short products. Repeated certificates for one congruence are used
through their gcd. At 420 the index-11 multiperfect number from Achim
Flammenkamp's table removes every prime outside its own support.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
See @renatocastro33, Left to Solve notes #1449999 and #1451541,
and https://wwwhomes.uni-bielefeld.de/achim/mpn.html.
-/

namespace A162657.Eleven

private theorem refine_period {X M : ℕ} (k : ℕ) (rows : List (ℕ × ℕ)) (hk : 0 < k)
    (hm : M ∣ X) (hit : ∀ i : Fin k, i.val ≠ 0 →
      ∃ v ∈ rows, v.1 ∣ M*k ∧ v.1 ∣ M*i.val+v.2)
    (excluded : ∀ v ∈ rows, ¬v.1 ∣ X+v.2) : M*k ∣ X := by
  obtain ⟨x,rfl⟩ := hm
  by_cases hn : x%k = 0
  · exact mul_dvd_mul (dvd_refl _) (Nat.dvd_of_mod_eq_zero hn)
  obtain ⟨v,hv,d,e⟩ := hit ⟨x%k,Nat.mod_lt x hk⟩ hn
  have h : M*(x%k) ≡ M*x [MOD M*k] := (Nat.mod_modEq x k).mul_left' M
  exact (excluded v hv (((h.add_right v.2).dvd_iff d).mp e)).elim

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b12_0_0 : Forces 2 1 11904 :=
  force 3795517768224134 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b12_1_0 : Forces 3 1 95232 :=
  force 3979888837117185379718 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b12_2_0 : Forces 3 2 52876800 :=
  force 4379737001840153129618292746501510 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b12_3_0 : Forces 4 2 109278720 :=
  force 4164753428461231331955719558 (by decide +kernel)

private def test12 : ℕ := 6550532224273442930688000

private theorem require12 {q X : ℕ} (hx : clash q X)
    (h : ¬q ∣ test12) : 12 ∣ X := by
  have e0 : ¬ 2 ∣ X+1 := by
    intro hd
    apply h
    exact (b12_0_0 hx hd).trans (by decide +kernel)
  have e1 : ¬ 3 ∣ X+1 := by
    intro hd
    apply h
    exact (b12_1_0 hx hd).trans (by decide +kernel)
  have e2 : ¬ 3 ∣ X+2 := by
    intro hd
    apply h
    exact (b12_2_0 hx hd).trans (by decide +kernel)
  have e3 : ¬ 4 ∣ X+2 := by
    intro hd
    apply h
    exact (b12_3_0 hx hd).trans (by decide +kernel)
  exact refine_period (M:=1) 12 [(2, 1), (3, 1), (3, 2), (4, 2)]
    (by decide) (one_dvd _) (by decide +kernel) (by simp [e0,e1,e2,e3])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b60_0_0 : Forces 5 1 383546880 :=
  force 3627094849015203777926 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b60_0_1 : Forces 5 1 25998336 :=
  force 4375934051248394261028427516628358 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b60_1_0 : Forces 10 2 115992 :=
  force 3459073652559238 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b60_1_1 : Forces 10 2 36288 :=
  force 3987959288755387379078 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b60_2_0 : Forces 15 3 61214082048 :=
  force 3988032961533926966097294757219718 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b60_2_1 : Forces 15 3 812894436215400045620736 :=
  force 3114384193389551246118194107589283827078 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b60_3_0 : Forces 20 4 4449694934439936 :=
  force 3730699582620357510963535058849158 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b60_3_1 : Forces 20 4 295945601102044416000 :=
  force 3110397855647133940875655066792867417478 (by decide +kernel)

private def test60 : ℕ := 4965054097783120925294592

private theorem require60 {q X : ℕ} (hx : clash q X) (hprev : 12 ∣ X)
    (h : ¬q ∣ test60) : 60 ∣ X := by
  have e0 : ¬ 5 ∣ X+1 := by
    intro hd
    apply h
    exact (Nat.dvd_gcd (b60_0_0 hx hd)
      (b60_0_1 hx (by omega))).trans (by decide +kernel)
  have e1 : ¬ 10 ∣ X+2 := by
    intro hd
    apply h
    exact (Nat.dvd_gcd (b60_1_0 hx hd)
      (b60_1_1 hx (by omega))).trans (by decide +kernel)
  have e2 : ¬ 15 ∣ X+3 := by
    intro hd
    apply h
    exact (Nat.dvd_gcd (b60_2_0 hx hd)
      (b60_2_1 hx (by omega))).trans (by decide +kernel)
  have e3 : ¬ 20 ∣ X+4 := by
    intro hd
    apply h
    exact (Nat.dvd_gcd (b60_3_0 hx hd)
      (b60_3_1 hx (by omega))).trans (by decide +kernel)
  exact refine_period (M:=12) 5 [(5, 1), (10, 2), (15, 3), (20, 4)]
    (by decide) hprev (by decide +kernel) (by simp [e0,e1,e2,e3])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b420_0_0 : Forces 7 1 4 :=
  force 3449 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b420_1_0 : Forces 14 2 197760 :=
  force 2919239033 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b420_2_0 : Forces 21 3 5532204160 :=
  force 3061043350736249 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b420_2_1 : Forces 21 3 6522915840 :=
  force 3209737261044685884806 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b420_3_0 : Forces 28 4 8426174976 :=
  force 3708952116408796335494 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b420_4_0 : Forces 35 5 1695437388633600 :=
  force 3700575070563823341072476069033159970182 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b420_4_1 : Forces 84 12 100567781764294510212356083249915857890610085185454080000 :=
  force 0x94a009e200ae000b1900b2a00c7d00c9100ceb00d4f00d5200d7900d7f02584025850bd86 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b420_5_0 : Forces 42 6 4111843935144960 :=
  force 3529142705597620609002016382930310 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b420_5_1 : Forces 42 6 89948521449994475520 :=
  force 3207159384230588086756735257169286 (by decide +kernel)

private def test420 : ℕ := 121999623135922050942761799076979461324800000

private theorem require420 {q X : ℕ} (hx : clash q X) (hprev : 60 ∣ X)
    (h : ¬q ∣ test420) : 420 ∣ X := by
  have e0 : ¬ 7 ∣ X+1 := by
    intro hd
    apply h
    exact (b420_0_0 hx hd).trans (by decide +kernel)
  have e1 : ¬ 14 ∣ X+2 := by
    intro hd
    apply h
    exact (b420_1_0 hx hd).trans (by decide +kernel)
  have e2 : ¬ 21 ∣ X+3 := by
    intro hd
    apply h
    exact (Nat.dvd_gcd (b420_2_0 hx hd)
      (b420_2_1 hx (by omega))).trans (by decide +kernel)
  have e3 : ¬ 28 ∣ X+4 := by
    intro hd
    apply h
    exact (b420_3_0 hx hd).trans (by decide +kernel)
  have e4 : ¬ 35 ∣ X+5 := by
    intro hd
    apply h
    exact (Nat.dvd_gcd (b420_4_0 hx hd)
      (b420_4_1 hx (by omega))).trans (by decide +kernel)
  have e5 : ¬ 42 ∣ X+6 := by
    intro hd
    apply h
    exact (Nat.dvd_gcd (b420_5_0 hx hd)
      (b420_5_1 hx (by omega))).trans (by decide +kernel)
  exact refine_period (M:=60) 7 [(7, 1), (14, 2), (21, 3), (28, 4), (35, 5), (42, 6)]
    (by decide) hprev (by decide +kernel) (by simp [e0,e1,e2,e3,e4,e5])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b2520_0_0 : Forces 8 4 385928828231127552 :=
  force 4028894319604847006994064258012336377222 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b2520_1_0 : Forces 9 3 552837106337967360000 :=
  force 3517947131604575025045663766640458763802271110 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b2520_2_0 : Forces 18 6 352850656053107726552137258874145975828480000 :=
  force 0x9dc00a1c00a4600cd500d2e00d4900d7900d7a00d7f02d83025840258509d86 (by decide +kernel)

private def test2520 : ℕ := 0x9ebaa4f19c91cd46c61100f367ea5fcee229d0acc8ffcf443829a7270180000000000

private theorem require2520 {q X : ℕ} (hx : clash q X) (hprev : 420 ∣ X)
    (h : ¬q ∣ test2520) : 2520 ∣ X := by
  have e0 : ¬ 8 ∣ X+4 := by
    intro hd
    apply h
    exact (b2520_0_0 hx hd).trans (by decide +kernel)
  have e1 : ¬ 9 ∣ X+3 := by
    intro hd
    apply h
    exact (b2520_1_0 hx hd).trans (by decide +kernel)
  have e2 : ¬ 18 ∣ X+6 := by
    intro hd
    apply h
    exact (b2520_2_0 hx hd).trans (by decide +kernel)
  exact refine_period (M:=420) 6 [(8, 4), (9, 3), (18, 6)]
    (by decide) hprev (by decide +kernel) (by simp [e0,e1,e2])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_0_0 : Forces 11 1 1664477280 :=
  force 3213875819318578 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_1_0 : Forces 22 2 3240 :=
  force 3781230559497606 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_2_0 : Forces 33 3 13946655129120 :=
  force 3533693833568895373969206662 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_3_0 : Forces 44 4 1359731463759360 :=
  force 3705346545228338028898633743617414 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_4_0 : Forces 55 5 38482092309257185031659717977600 :=
  force 2964609200167123723227681525595074844708326790 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_5_0 : Forces 66 6 984886334603562746880000 :=
  force 3208524248110390597310057805333340670716300678 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_6_0 : Forces 77 7 3889898514966048037122539520000 :=
  force 4473719994706138073512005139648798824164673957673540215668514182 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_7_0 : Forces 88 8 25619135419248879630649388386312819320894259200000 :=
  force 0xa5b00a8700b6b00bd700c6900d2400d3200d5000d5200d5900d6700d7902584025850bd86 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_8_0 : Forces 99 9 0x610d2f4886a4e12c1c46d9d15f487c4520541fec503f825c94e431d44b7725913030094eb16321d92eaa837729e57bdbcc9c19e670000 :=
  force 0x801008020099f00afa00b6b00ba900bac00c6900d0000d3200d67025840258504d86 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem b27720_9_0 : Forces 110 10 0x1ff90b6fecebb753b726d9a2d2d79d9000af1a0d6ccfe7abc6ac7531f97de479566800000 :=
  force 0x84f0086d008d70092d00b6b00b7f00c6900c7e00ccc00d3200d3d00d5200d7901d8302584025850bd86 (by decide +kernel)

private def test27720 : ℕ := 0x49f263368e147be311250b54c09884793ead1e4ec8c49eaaf6052b395faff9f66fedef0e61990454d447cc41ed994b124b06e98a17e60dab3cec7dee4e75532cc43208e250704f66da51925194e5c82a3dab5c888704e95342ffb029cf391cc1840e1176984bc66a44c7903068e895666e08979f87aba77469be76fba693c1b9397d2e747cc66bc4083ed806cb377bacf61c9fe1e0000000000000000000000000000000

private theorem require27720 {q X : ℕ} (hx : clash q X) (hprev : 2520 ∣ X)
    (h : ¬q ∣ test27720) : 27720 ∣ X := by
  have e0 : ¬ 11 ∣ X+1 := by
    intro hd
    apply h
    exact (b27720_0_0 hx hd).trans (by decide +kernel)
  have e1 : ¬ 22 ∣ X+2 := by
    intro hd
    apply h
    exact (b27720_1_0 hx hd).trans (by decide +kernel)
  have e2 : ¬ 33 ∣ X+3 := by
    intro hd
    apply h
    exact (b27720_2_0 hx hd).trans (by decide +kernel)
  have e3 : ¬ 44 ∣ X+4 := by
    intro hd
    apply h
    exact (b27720_3_0 hx hd).trans (by decide +kernel)
  have e4 : ¬ 55 ∣ X+5 := by
    intro hd
    apply h
    exact (b27720_4_0 hx hd).trans (by decide +kernel)
  have e5 : ¬ 66 ∣ X+6 := by
    intro hd
    apply h
    exact (b27720_5_0 hx hd).trans (by decide +kernel)
  have e6 : ¬ 77 ∣ X+7 := by
    intro hd
    apply h
    exact (b27720_6_0 hx hd).trans (by decide +kernel)
  have e7 : ¬ 88 ∣ X+8 := by
    intro hd
    apply h
    exact (b27720_7_0 hx hd).trans (by decide +kernel)
  have e8 : ¬ 99 ∣ X+9 := by
    intro hd
    apply h
    exact (b27720_8_0 hx hd).trans (by decide +kernel)
  have e9 : ¬ 110 ∣ X+10 := by
    intro hd
    apply h
    exact (b27720_9_0 hx hd).trans (by decide +kernel)
  exact refine_period (M:=2520) 11 [(11, 1), (22, 2), (33, 3), (44, 4), (55, 5), (66, 6), (77, 7), (88, 8), (99, 9), (110, 10)]
    (by decide) hprev (by decide +kernel) (by simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9])


def risk (K : ℕ) : ℕ :=
  if K = 12 then test12 else
  if K = 60 then test12*test60 else
  if K = 420 then test12*test60*test420 else
  if K = 2520 then test12*test60*test420*test2520 else
  test12*test60*test420*test2520*test27720

theorem risk_sound : SoundRisk risk := by
  intro q X K h hk hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  have h12 : 12 ∣ X := require12 h (fun hit => hn (hit.trans (by
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> decide +kernel)))
  rcases hk with rfl|hk
  · exact h12
  have h60 : 60 ∣ X := require60 h h12 (fun hit => hn (hit.trans (by
    rcases hk with rfl|rfl|rfl|rfl <;> decide +kernel)))
  rcases hk with rfl|hk
  · exact h60
  have h420 : 420 ∣ X := require420 h h60 (fun hit => hn (hit.trans (by
    rcases hk with rfl|rfl|rfl <;> decide +kernel)))
  rcases hk with rfl|hk
  · exact h420
  have h2520 : 2520 ∣ X := require2520 h h420 (fun hit => hn (hit.trans (by
    rcases hk with rfl|rfl <;> decide +kernel)))
  rcases hk with rfl|rfl
  · exact h2520
  · exact require27720 h h2520 (fun hit => hn (hit.trans (by decide +kernel)))

private def major : ℕ := (0xfc8c2980f8c40de885d4d30519982d54db37949284aa541691ad09359226e84088eee94e9fe07f2ed0c1ee0b407f7f841772051ee9ff395c30b27a3916fba94c098b8995de5a07af3aa6f67b1236c87741dcb2d8b5390117ce7f919ee44093d851589d1af0c964902af781d5d6f205bbeb6bc6e4556c8b44a787e1d862242b4aced5dc01f9e8dbd5a1d18ed66add1884be078190d8be6178fbfbd390dececafba9c9af0b55c960655eecb388419b332485ff73ec6242f0a40491614db971c1bbd75c090838a842fad703de2d7edafd8a1e310b1623257afd52ec7c6cf028fe328c753347cf8476000c48ad43a89475c4e6cf5a1c9f1a4294524a2ecc35c6e99a853e0d47a14b736a08730d2f30e7a90f5af1ac6937ab15d8be92f2667fab1f64bce7475e8ff1dc2d33faeb3249bd3ebae2d19f112ef0b72827d2cedb4b55a73e3fdac67d1a36a026cf6975598befbe8b251188a607471dbb529dc57e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * 2^0 +
      0x35d953e151b6268b0fba36ec6927aa8b1323bfca881034e5ab7afb8a51083d682743ea9578db8e3cf1f74e470c491bf385b311b26dbac278ab9646ae94e8f96dce93026daa9772da3cd5dc394ee09dcf023a034626c4d647a6df403af357f140f9c3aaff0829857b63ab15b5303928dba3277262bb39d9ce605e18c6cbcef5a16124cd0984bb2d084d244fe4a823af068c48926bbbdfc98747805d7ca0d656e93a33db972dd0005b14bf8727024d2928e45868d5cae9517f203695b6473fcd176e613e59f24b91ecf671859a2ec0ec99266f20b837aedc509ab4cb6cee2b3d25d9d7f8a3e8b7230d051460ef1fc830c4b6c423f9c1d2120493545dd17d7c62c5a2e9b8a05e1b95c128a0f9b0f34a3db521b28765d0bf56b243a1140c636fd0bb91e6fc01b35e3a53664f51da682d089e97e30137a6464 * 2^3200)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem index_eleven : Forces 28 28 major :=
  force (0xaf900afd00b0400b0e00b2300b2a00b3b00b4000b4600b5d00b7300b8700b8e00b9200b9400ba100baa00bb000bb600bc700bc800bcb00bd100bd200bf300bf400bff00c0600c0c00c1100c1900c2300c2c00c3300c3500c3600c3700c3a00c4800c4b00c4e00c5200c5d0146c00c7500c7600c7d00c7f00c8400c850148600c8b00c8c00c9100c9b00ca000ca400ca600cae00cb600cbc00cc000cc400cca00cd400ce200ce7014e800ceb00cef00cf300cf5014f600cf900cfd00cfe00d0900d0a00d0b00d1100d1200d1e00d1f00d2100d2400d27015280152a00d2b00d2c00d2e00d3200d3301d3400d3500d3800d3900d3c00d3d00d3e00d4200d440154501d4600d4800d4900d4a00d4c0154d00d4e0154f00d5300d550155600d570155800d5901d5a00d5b00d5c00d5d00d5f00d600156100d6201d6301d640256500d6602d6700d680156902d6a0156b0156c01d6d0156e0156f01570025710257202573035740357500d7600d7703578025790457a0257b0457c04d7d0557e06d7f05d800b58118d8324d8448d85ced86 * 2^0 +
      0x8040080b0081c00831008370083e008400085d0085e008610086a0086b008770087a0087e0087f0088a0088b00898008b0008b2008c6008c8008c9008cb008e4008ff00903009070090900910009200092a00942009460094a0094b009520096000961009760097f00980009880098c00999009a9009ae009b2009b9009c1009d4009d5009e2009ea00a0b00a1800a1e00a2700a2900a3700a3e00a4c00a5600a5800a6200a7200a7400a7700a8000a9400ab200ab400ab500ac000ac200ad000ad400ae000aed * 2^3200) (by decide +kernel)

def candidates : List ℕ :=
  [2, 3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41,
   43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 181, 191, 193, 197, 199, 211, 223, 227, 229,
   239, 263, 269, 271, 277, 283, 293, 307, 313, 317, 331, 347,
   367, 373, 379, 397, 401, 421, 431, 433, 439, 461, 467, 479,
   487, 499, 503, 523, 557, 569, 571, 647, 653, 691, 701, 709,
   809, 811, 853, 877, 881, 887, 937, 967, 991, 997, 1051, 1181,
   1303, 1381, 1439, 1459, 1499, 1609, 1723, 1741, 1787, 1831, 1933, 1993,
   2003, 2081, 2099, 2113, 2221, 2243, 2357, 2377, 2551, 2801, 3089, 3169,
   3217, 3299, 3571, 3637, 3659, 3739, 3779, 3881, 4099, 4271, 4813, 5101,
   5419, 5659, 6131, 6143, 7477, 7523, 7793, 8011, 8089, 8647, 9103, 9431,
   10271, 11243, 11317, 11807, 12739, 14401, 17293, 20149, 20809, 21019, 23669, 24571,
   30091, 33347, 36833, 38197, 41617, 45319, 51853, 53299, 69499, 70841, 79903, 81343,
   83233, 113171, 133387, 168151, 175897, 178481, 226871, 256129, 261031, 282281, 339769, 362801,
   488021, 522061, 583367, 601819, 732541, 1378561, 1623931, 1856069, 1857829, 2796203, 3148693, 3500201,
   3691019, 5063713, 6385987, 9170881, 9753949, 12771973, 12806449, 15845771, 28792661, 29010221, 39449441, 52982021,
   55527473, 73285801, 85969831, 171939661, 256128979, 538756213, 634569679, 657001381, 795217607, 1068037759, 3336809191, 11888981537,
   13094761817, 13971969971, 15768033143, 48866499161, 52379047267, 168749965921, 520567284043, 546668492677, 2104693430669, 2232578641663, 3123403704257, 3937230404603,
   8737481256739, 10052678938039, 31280679788951, 42166482463639, 45920153384867, 9460375336977361, 18977800907065531, 79787519018560501, 455467221769572743, 2519545342349331183143, 38488154120055537150068589763279, 6113142872404227834840443898241613032969]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem candidate_primes : ∀ q ∈ candidates, Nat.Prime q := by
  have eq : candidates = ([1414, 1413, 1412, 1411, 1409, 1408, 1407, 1406, 1405, 1404, 1403, 1402,
   1401, 1400, 1399, 1398, 1397, 1396, 1395, 1394, 1393, 1392, 1391, 1390,
   1389, 1388, 1387, 1386, 1385, 1384, 1383, 1382, 1381, 1380, 1379, 1378,
   1377, 1376, 1375, 1373, 1372, 1371, 1370, 1369, 1368, 1367, 1366, 1365,
   1363, 1359, 1358, 1357, 1356, 1354, 1353, 1352, 1350, 1349, 1348, 1346,
   1342, 1341, 1340, 1337, 1336, 1333, 1332, 1331, 1330, 1326, 1324, 1323,
   1322, 1320, 1319, 1316, 1313, 1311, 1310, 1298, 1297, 1291, 1290, 1289,
   1278, 1277, 1273, 1270, 1269, 1267, 1263, 1259, 1256, 1255, 1250, 1236,
   1226, 1220, 1216, 1212, 1206, 1198, 1190, 1188, 1184, 1179, 1169, 1164,
   1163, 1158, 1157, 1156, 1151, 1149, 1142, 1141, 1132, 1117, 1106, 1102,
   1099, 1096, 1082, 1079, 1078, 1077, 1075, 1068, 1059, 1049, 1041, 1036,
   1030, 1023, 1012, 1011, 978, 977, 971, 968, 967, 950, 944, 938,
   929, 916, 914, 910, 903, 883, 861, 838, 832, 827, 810, 803,
   782, 772, 765, 761, 749, 736, 724, 720, 706, 704, 693, 692,
   690, 660, 640, 631, 628, 626, 610, 600, 598, 588, 574, 567,
   553, 551, 542, 536, 523, 490, 482, 469, 468, 449, 441, 434,
   430, 425, 409, 396, 392, 384, 383, 374, 353, 352, 338, 331,
   330, 326, 322, 298, 288, 272, 265, 263, 259, 255, 228, 203,
   201, 200, 198, 178, 176, 152, 139, 138, 127, 126, 122, 119,
   107, 106, 97, 94, 93, 64, 62, 55, 49, 28, 11, 4] : List ℕ).map Primes.atIndex := by decide +kernel
  intro q h
  rw [eq] at h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact Primes.atIndex_prime i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
theorem within {q X : ℕ} (h : clash q X) : q ∈ candidates := by
  have div : q ∣ risk 420 * major := by
    by_cases bad : q ∣ risk 420
    · exact bad.mul_right _
    have hd := risk_sound h (K:=420) (by decide) bad
    exact (index_eleven h (by omega)).mul_left _
  exact Pair.common h.1 div _ candidate_primes (by decide +kernel)

end A162657.Eleven

/-!
# Two-prime denominators at 11 outside an explicit finite list

The certificates below are evaluated in the kernel. Each uses one
multiplier when 11 divides the divisor sum at q and a second multiplier
for the opposite direction after a necessary congruence on the exponent.
The remaining list is a limitation of the method.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven

def exceptions : List ℕ :=
  [1933, 2221, 2357, 4813, 7477, 33347,
   38197, 45319, 51853, 69499, 133387, 601819,
   1623931, 3148693, 15845771, 52982021, 55527473, 538756213,
   795217607, 3336809191, 48866499161, 520567284043, 3123403704257, 3937230404603,
   18977800907065531, 79787519018560501, 455467221769572743]

private def previous : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
   61, 67, 71, 73, 79, 83, 89, 97, 109, 113, 127, 151,
   181, 211]

private theorem earlier {q : ℕ} (h : q ∈ previous) (a b : ℕ) : Realized (11^a*q^b) := by
  simp only [previous,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pair11_13 a b
  · exact pair11_17 a b
  · exact pair11_19 a b
  · exact pair11_23 a b
  · exact pair11_29 a b
  · exact pair11_31 a b
  · exact pair11_37 a b
  · exact pair11_41 a b
  · exact pair11_43 a b
  · exact pair11_47 a b
  · exact pair11_53 a b
  · exact pair11_59 a b
  · exact pair11_61 a b
  · exact pair11_67 a b
  · exact pair11_71 a b
  · exact pair11_73 a b
  · exact pair11_79 a b
  · exact pair11_83 a b
  · exact pair11_89 a b
  · exact pair11_97 a b
  · exact pair11_109 a b
  · exact pair11_113 a b
  · exact pair11_127 a b
  · exact pair11_151 a b
  · exact pair11_181 a b
  · exact pair11_211 a b

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def group0 : List Case :=
  [⟨101,420,10,1,2442,
      2358⟩,
   ⟨103,12,5,1,2437,
      0xa8100b9600c8100d6500d7400d7500d7b00d7c00d7f00d8000d8100d8300d8400d8519586⟩,
   ⟨107,60,10,1,3795517768224134,
      3953806025396421312084698742132102⟩,
   ⟨131,420,2,1,3795517768224134,
      2721057539⟩,
   ⟨137,60,5,1,4155082021904314292115623302,
      3803284425081834615653545349⟩,
   ⟨139,12,10,1,3795517768224134,
      0xa8100b9600c8100d6c00d7400d7500d7c00d7f00d8000d8100d8300d8400d8519586⟩,
   ⟨149,60,10,1,10559713302289798,
      2340⟩,
   ⟨157,12,5,1,2906518908631627353478,
      0x8f000906009ba00ae500cda00d7500d7600d7b00d7c00d7e00d7f00d8100d8300d8400d851ed86⟩,
   ⟨163,420,5,1,3775821723105189973382,
      0x936009870099500a1900a2300a7000bb800d6000d7300d7c00d7e00d831d586⟩,
   ⟨167,60,10,1,3358,
      2453⟩,
   ⟨173,420,10,1,3431,
      0x936009870099500a1900a2300af700bb800c6000ca600d3400d5800d6000d7300d7c00d7e00d7f00d8300d8523d86⟩,
   ⟨191,60,5,1,2948,
      2828889674905100179970467201⟩,
   ⟨193,60,10,1,3220473177460102,
      3942896929294266559823882968580117571903744395134597956532168796671366⟩,
   ⟨197,12,2,1,3795522063191430,
      3727016596573139007922019813871387651542660486⟩,
   ⟨199,420,11,1,2435421875228038,
      3023⟩,
   ⟨223,60,5,1,3977582986411388194182,
      0x90b00995009f900a9500bdb00c4a00d5e00d6000d7c00d7f00d8300d8400d8512586⟩,
   ⟨227,60,10,1,3795517768224134,
      2701297686740969983218⟩,
   ⟨229,12,5,1,2694381351783969607046,
      0xa8d00bc400d7100d7500d7700d7b00d7c00d7f00d8100d8300d8400d8513586⟩,
   ⟨239,420,10,1,3619704198,
      0x8ae009360098700995009e000a0300a1900a2300a8100b1c00b4500bb800bcf00ca600d3400d3c00d4200d4b00d5800d5900d6000d6800d7300d7800d7c00d7e00d7f00d8300d853b586⟩,
   ⟨263,420,2,1,3795517768224134,
      2493516586⟩,
   ⟨269,420,5,1,2883290860631355211157360006,
      0x8bb009360098700995009e000a0300a1900a1a00a2300a7e00b1c00bb800be800ca600cad00d3400d3c00d5800d5900d6000d6200d7100d7300d7c00d7e00d7f00d8300d8400d8531586⟩,
   ⟨271,60,10,1,3619704198,
      0x99500b7f00c0600c4a00cda00d4300d5e00d6000d6800d7500d7b00d7c00d7f00d8100d8300d8400d8514d86⟩,
   ⟨277,60,10,1,3977582986411390291334,
      0x8380083c00924009270093e0096d00995009bf00b7f00be900c4a00c4d00c7e00ca200cda00cf200cf600d4300d5600d5e00d6000d6400d7200d7500d7b00d7c00d7d00d7f00d8000d8100d8300d8400d851a586⟩,
   ⟨283,420,10,1,3795517768224134,
      0x899009360098700995009e000a0300a1900a2300b7400bb800bcf00c7700ca600d2800d3400d5800d5900d6000d7100d7300d7c00d7e00d7f00d8300d8400d852ed86⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem group0_ok : ∀ c ∈ group0, c.Valid risk := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def group1 : List Case :=
  [⟨293,420,10,1,3795517766126982,
      2710572245⟩,
   ⟨307,60,2,1,3795517768224134,
      2701297686740969985408⟩,
   ⟨313,420,5,1,2534377921727878,
      3110397342248598536010231147889312152964⟩,
   ⟨317,420,5,1,3918783989676441095558,
      2566262608628884⟩,
   ⟨331,60,11,1,3979888831619627240838,
      3612349820⟩,
   ⟨347,420,10,1,3374,
      0x8ae009360098700995009e000a0300a1900a2300a8100b4500bb800bcf00ca600cd500d3400d4b00d5300d5800d5900d6000d6800d7300d7800d7c00d7e00d7f00d8300d853b586⟩,
   ⟨367,420,5,1,3923395671296812535174,
      0x8e8009360098700995009e000a0300a1900a2300b1c00b5e00bb800bcf00ca600cd500d0c00d3400d3c00d5800d5900d6000d7300d7c00d7e00d7f00d8300d852bd86⟩,
   ⟨373,420,2,1,3979888833818650496390,
      3085962366⟩,
   ⟨379,60,5,1,3977582986411388194182,
      3988032814044934315016873579646342⟩,
   ⟨397,2520,11,1,3979888831619627240838,
      0x924009250093600995009bb00a7900ae800af100b4c00bb800bc000c2200c6e00cda00d4300d5d00d6c07581⟩,
   ⟨401,2520,5,1,3280,
      0x819008260084c0087800879008900089e008a9008ac008b1008ba008bd008bf009150091e00933009360093a0093c0093d00964009870099500997009b5009b7009df009e0009e2009fd009fe00a0300a0e00a1900a1c00a1f00a2300a3a00a3f00a4600ad700b1c00b2f00b3300b4c00b5000b5e00b5f00b9300b9900ba500bb100bb800bbb00bc000bcc00bcf00bd700bf700c0600c1200c1a00c1d00c2200c4a00c8a00c9300ca600cb900cc400cd500cfb00d0400d0b00d1300d1500d2400d2700d3000d3400d3500d3b00d3c00d4300d4900d4b00d4d00d5800d5900d5d00d5e00d5f00d6000d6100d6600d6800d6900d6c00d6d00d6e00d7000d7100d7200d7300d7400d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d858d586⟩,
   ⟨421,420,5,1,3760333386698118,
      2447378739⟩,
   ⟨431,60,10,1,3619704198,
      0x9270093e00995009bf009d100ba400c4a00cf200d4400d5600d5e00d6000d7000d7c00d7f00d8300d8515586⟩,
   ⟨433,420,5,1,3722787333893277109638,
      0x94a00b2a00b5000b7f00c4a00c9300ca600d3400d5e00d7300d7700d7d00d7e00d8000d840d58500d86⟩,
   ⟨439,60,2,1,3795517768224134,
      0x924009270093e0096d00995009bf00b7f00be900c4a00c7e00ca200cda00cf200cf600d4300d4c00d5600d5e00d6000d6400d6500d7200d7500d7b00d7c00d7d00d7f00d8000d8100d8300d8400d851a586⟩,
   ⟨461,420,2,1,3795517766126982,
      0x80f008190081e00820008380083c0086b008780089e008bd008ec0091d0091e009240092700933009360093a0093d0093e0094a00964009870098b00995009bb009bf009c5009d4009e0009e2009e3009ed00a0300a1900a1a00a2300a3f00a7a00ab000b0300b1c00b2a00b3e00b4c00b5000b5e00b7700b7f00b9e00bb800bc300bcf00bf700c1b00c4300c4a00c7e00c8200c8900c9300c9400ca600cc500cd500cd800cda00ce600cf000cf200d0400d0900d1f00d2c00d3400d3700d3c00d4000d4300d4500d4900d5500d5600d5700d5800d5900d5d00d5e00d6000d6400d6800d6900d6d00d6f00d7300d7400d7500d7600d7700d7a00d7b03d7c01d7d01d7e01d7f02d8004581085831258417d8541d86⟩,
   ⟨467,60,5,1,3977582986411388194182,
      2965498684515012177663370627⟩,
   ⟨479,420,10,1,3619704198,
      0x84600878008800089e008af008bd008d600902009360093a0093d009730097a00987009950099a009c5009e0009e2009ed00a0300a1900a2300a3f00b1c00b4c00b5000b5e00bb800bcf00c3600c4600c4a00c9300ca600cd500ce700d1900d2800d3400d3c00d4700d5800d5900d5e00d6000d6800d7000d7300d7400d7500d7600d7700d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d854e586⟩,
   ⟨487,420,5,1,3944148262777789631878,
      0x936009870099500a1300a1900a2300bb800d6000d6800d7300d7c00d7e00d831f586⟩,
   ⟨499,420,5,1,4155082021904314292115623302,
      0x899009360098700995009e000a0300a1900a2300b7400bb800bcf00c7700ca600d3400d4a00d5800d5900d6000d7100d7300d7c00d7e00d7f00d8300d8400d852ed86⟩,
   ⟨503,420,10,1,3795517768224134,
      0x878008bd0090b009360098700995009e0009f900a0300a1900a2300a4000a9500b1c00bb800bcf00c2700c8a00ca600d3400d3c00d5700d5800d5900d6000d6800d7300d7c00d7e00d7f00d8300d8400d8537586⟩,
   ⟨523,420,10,1,3431,
      0x80f008190081e00820008380083c0085600878008940089e008bd008be0091e009240092700933009360093a0093d0093e0094a009640098700995009bb009bf009c5009e0009e2009ed00a0300a1600a1900a2300a3f00ab000b0300b1c00b2a00b4c00b5000b5e00b7f00bb800bcf00bf700c1b00c4300c4a00c6e00c7e00c8900c9300c9400ca600cd500cd800cda00ce600cf000cf200d0400d0900d1f00d3400d3700d3c00d4300d4500d4900d5600d5700d5800d5900d5d00d5e00d6000d6400d6800d6900d6d00d7100d7300d7400d7500d7600d7700d7a00d7b03d7c01d7d0157e0457f20586⟩,
   ⟨557,60,10,1,3795522063191430,
      0x92e0099500b7000b8000bce00c4a00cda00d5000d5e00d6000d6c00d7500d7b00d7c00d7f00d8100d8300d8400d8514586⟩,
   ⟨569,420,10,1,2959,
      2557480003⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem group1_ok : ∀ c ∈ group1, c.Valid risk := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def group2 : List Case :=
  [⟨571,420,2,1,3795517768224134,
      0x8780089e008bd0091e0092700933009360093a0093d0093e0098700995009bf009e0009e200a0300a1900a2300a2500a3f00b5e00bb800bcf00c9400ca600cd500cf200d3400d5900d6000d6800d7300d7e38d86⟩,
   ⟨647,420,5,1,2588312573360139685254,
      0x84b00878008bd009360098700995009e0009e200a0300a1900a2300ac600b1c00b2d00b4c00b5e00bb800bcf00c4400ca600cd500d3400d3c00d5800d5900d6000d6800d7300d7c00d7e00d7f00d8300d8538586⟩,
   ⟨653,420,5,1,2675934435086934494598,
      0x9360098700995009e000a0300a1900a2300a8100b9600bb800be400c8100ca600d3400d6000d6c00d7300d7c00d7e00d7f00d8300d8400d8532d86⟩,
   ⟨691,420,5,1,4164753428461235723559783814,
      0x864008780089e008bd008c3009360093a0093d009640098700995009e0009e200a0300a1900a2300a2500a3f00a7500acb00b1c00b4c00b5000b5e00bb800bcf00bf700c4a00c9300ca600cd500d3400d3c00d5800d5900d5e00d6000d6800d6f00d7300d7400d7500d7700d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d854bd86⟩,
   ⟨701,420,10,1,3795522063191430,
      0x9270093e00987009bf009e000a0300b1c00bcf00c4300cf200d1f00d3c00d5600d7b0357f⟩,
   ⟨709,420,5,1,2991774758882694,
      3051359259⟩,
   ⟨809,2520,10,1,10559717597257094,
      (0x8bd008bf008c9009150091e0092400925009270093100933009360093a0093c0093d0093e0094a009640096e009870099500997009a9009b5009b7009bb009bf009c3009c5009d1009dc009df009e0009e2009ed009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600aa500ab000aba00ad700ae800af200b0300b1700b1c00b2000b2a00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900ba400bb100bb800bbb00bc000bc700bcb00bcc00bcf00bd700bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c9000c9300c9400ca300ca600cb900cc400cd500cda00ce600ce800cee00cf000cf200d0300d0400d0900d0b00d1300d1500d1f00d2400d2700d3000d3300d3400d3b00d3c00d4300d4500d4600d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d740357500d7600d7700d7800d7a00d7b0557c0257d09d7e0a581095830e58515586 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c008730087800879008900089e008a9008ab008b0008b1008b9008ba * 2^3200)⟩,
   ⟨811,27720,10,1,3795517768224134,
      0x84400857008d5009390093c00995009f100a0100a1900a5b00a8700af200b4800bb100bcc00bd700cbd00cd500ce000cf500d0700d1300d4400d4900d5d00d6000d6e00d7000d7a00d810d583⟩,
   ⟨853,420,10,1,3795517766126982,
      0x86a00936009870099500a1900a2300bb800ca600d3400d7300d7800d7c00d7e00d7f00d8300d8522586⟩,
   ⟨877,60,10,1,3378,
      0x924009270093e0096d00995009bf00b7f00be900c4a00c4d00c7e00ca200cda00cf200d4300d4c00d5600d5e00d6000d6400d6500d7200d7500d7b00d7c00d7d00d7f00d8000d8100d8300d8400d851a586⟩,
   ⟨881,60,11,1,2921506888195813428614,
      0x924009270093e00995009bf00a6900aa300b7f00c4a00c4c00c7e00cda00cf200d4300d5600d5e00d6000d6400d6f00d7200d7500d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d851b586⟩,
   ⟨887,27720,10,1,2392,
      0x8210082a00836008440084a008570085b008600086e0086f008750087800879008810088200888008a0008a1008a4008b1008b4008bd008bf008c1008cf008d3008d5008dc008fc0091a0091b0091e0092b00933009390093a0094a00954009640096500968009690097d0098700997009af009b7009bb009c6009d8009eb009f100a0400a2000a2600a2d00a3200a5e00a6800a6b00a6d00a7f00aba00abd00abf00ac900ad600af600b1e00b2a00b6200b6500b6b00b7f00b8c00bf700c1a00c2000c2900c3800c3c00c4300c4a00c5f00c6600c6900c7100c7e00c8a00c9300c9400ced00cf000cf500cfa00d0c00d1700d1f00d2000d2700d3000d3100d3400d3b00d4000d4500d4b00d5100d5400d5600d5e00d6400d6600d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d8446d8500d86⟩,
   ⟨937,420,10,1,3795517766126982,
      0x878008bd009360098700995009e000a0300a1900a2300aae00b1c00b4c00b5e00bb800bc400bcf00bf200ca600cd500d3400d3c00d5800d5900d6000d6800d7100d7300d7c00d7e00d7f00d8300d853a586⟩,
   ⟨967,60,2,1,3795517768224134,
      0x924009270093e0097700995009bf00b7f00bfc00c4a00c7e00cc600cda00cf200d4300d5600d5e00d6000d6400d6800d7200d7500d7b00d7c00d7d00d7f00d8000d8100d8300d8400d851bd86⟩,
   ⟨991,420,11,1,3979888831619627240838,
      0x84700865008780089e008bd008db0090b0091e009240092700933009360093a0093d0093e0094a009640098700995009bb009bf009c5009e0009e2009ed009f900a0300a1900a2300a3f00a9500ab000b1c00b2a00b4c00b5000b5e00b7f00bb800bcf00bdb00bf700c1b00c4300c4a00c7e00c8900c9100c9300c9400ca600cd500cda00ce600cf000cf200d0900d1f00d3400d3500d3c00d4300d4500d4900d5600d5700d5800d5900d5d00d5e00d6000d6400d6800d6d00d7200d7300d7400d7500d7600d7700d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d855c586⟩,
   ⟨997,420,10,1,2436,
      0x84600878008800089e008af008bd008d600902009360093a0093d009730097a00987009950099a009e0009e200a0300a1900a2300a3f00b1c00b4c00b5000b5e00bb800bcf00c3600c4600c4a00c9300ca600cd500d1900d2b00d3400d3c00d4700d5800d5900d5d00d5e00d6000d6800d6d00d7000d7300d7400d7500d7700d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d854e586⟩,
   ⟨1051,2520,10,1,3407,
      0x81900866008900089e008b1008ba008cd008d90091500927009360093c0093d0093e00986009870099500997009b5009b7009bf009cf009df009e0009e2009fd009fe00a0300a0c00a1900a1c00a2300a3f00a4600ad700b1c00b2f00b3300b5000b5e00b5f00b9300b9900bb100bb800bbb00bc000bc400bcc00bcf00bd700c0600c0f00c1200c1a00c1d00c2200c4a00c5c00c6100c8900c8a00c8b00c8d00c9300ca600cb900cd500cf200d0400d0c00d1300d1500d2400d2700d2900d3000d3400d3500d3b00d3c00d4b00d4d00d5600d5800d5900d5e00d6000d6100d6800d6c00d6f00d7000d7100d7200d7300d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d858ed86⟩,
   ⟨1181,27720,5,1,3057551625735126404486,
      2522594694097684925113⟩,
   ⟨1303,2520,5,1,3969512535879142362502,
      0x820008220086b0089e008b1008c800915009250093d0094a0098700997009b7009bb009d4009dc009fd00a1c00a4600ae800af200b2a00b3300b4700b4800b5000b5e00b9900bc000bcf00c0600c1200c1a00c1b00c2200c4300c4a00c8900ce600cf000d0200d0900d1500d1f00d3000d3c00d5900d5e00d6400d6f00d7100d7d00d7f12584⟩,
   ⟨1381,2520,10,1,3133,
      2274363583⟩,
   ⟨1439,27720,5,1,2606945501449578,
      0x80b008210082a0083600840008440084a008570085b008600086e0086f008790087f008810088200888008a1008a4008b4008bf008c1008c6008cf008d5008dc008fc009070091a0092b009390094a00954009680096900987009ae009af009b7009bb009c6009d5009d8009ea009eb009f100a0400a2000a2900a2d00a3200a3e00a5e00a6800a6b00a7f00a9400aa600aba00abd00abf00ac900ad600af600b1e00b2a00b5000b6200b6500b6b00b7f00b8c00b9400baa00c1a00c2000c2900c4300c4a00c5f00c6900c7100c7e00c9300cd100ced00cf000cf500d0c00d1700d1f00d2000d2100d2700d2b00d3000d3400d3b00d4000d4b00d5100d5400d5600d5e00d6400d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d8448d8500d86⟩,
   ⟨1459,27720,10,1,3795517768224134,
      0x81900821008300084400850008570085b0086f008790088c008900089f008a1008ad008b1008ba008bf008c1008d5008fe0090c009150091b0091c009270092b00936009390093c0093e009400096800987009950099b009af009b7009bf009e0009f1009fd00a0300a1900a1c00a2000a2300a3600a4200a4600a5e00a6800a6d00a7d00ab600ab900ac900ace00ad700afe00b2600b3300b5900b5f00b9900ba800bb800bbb00bc000bcc00bf800c0600c0e00c1200c1300c1400c1d00c2200c3800c4c00c7300c7a00c9600cb900cbd00cc400cfa00d0300d0400d0700d1500d1600d1900d2200d2400d2d00d3100d3400d3b00d4400d4d00d5100d5600d5700d5800d5900d6000d6100d6800d6b00d6c00d7000d7100d7300d7400d7600d7800d7c00d7e00d7f00d8300d85c0586⟩,
   ⟨1499,420,5,1,3431,
      0x90b00936009670098700995009e0009f900a0300a1900a2300a4000a9500b1c00bb800bcf00bdb00c2700c8a00ca600cd500d2700d3400d3c00d5700d5800d5900d5e00d6000d7300d7c00d7e00d7f00d8300d8537586⟩,
   ⟨1609,420,5,1,3977582986411388194182,
      0x85c0086300878008bd00929009360098700995009e000a0300a1900a2300a3d00b1c00b2c00b4c00b5e00bb800bcf00c6200ca600cd500d1500d3400d3c00d4d00d5800d5900d6000d6300d6800d7100d7300d7800d7c00d7e00d7f00d8300d8543586⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem group2_ok : ∀ c ∈ group2, c.Valid risk := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def group3 : List Case :=
  [⟨1723,420,10,1,3795517768224134,
      2738886610523514⟩,
   ⟨1741,27720,5,1,4375934051248394261028427516628358,
      2550265649136599571830⟩,
   ⟨1787,27720,5,1,2515678518569908325766,
      0x80a0081300819008210084400850008570085b0086f008790088c008900089f008a1008ad008b1008ba008bf008c1008d5008e7008fe0090b0090c009150091a0091b0091c009270092b00936009390093c0093e009400096800987009950099b009af009b7009bf009dc009e0009f1009f9009fd00a0300a1900a1c00a2000a2300a3600a4200a4600a5e00a6800a6d00a8200a9500ab900ac700ac900ad700afe00b2600b3300b5000b5600b5900b5f00b9900ba800baf00bb100bb800bbb00bc000bcc00bdb00bf800c0600c0e00c1200c1300c1400c1d00c2200c3800c7300c7a00c9300c9600ca600cb300cb900cbd00cbf00cc400cf100cf200cfa00d0200d0300d0400d0700d0c00d1300d1500d1900d2d00d3100d3400d3b00d3c00d4400d4d00d5100d5600d5700d5800d5900d6000d6100d6800d6b00d6c00d7000d7100d7300d7400d7600d7800d7c00d7e00d7f00d8300d85cb586⟩,
   ⟨1831,2520,5,1,2499808558,
      0x8190082b008900089e008a9008b1008ba00915009360093d009870099500997009b5009b7009df009e0009e2009fd009fe00a0300a0e00a1900a1c00a2300a3a00a3f00a4600ad700b1c00b2f00b4c00b5000b5e00b5f00b9300bb100bb800bbb00bc000bcf00bd700c1200c1900c1a00c1d00c2200c4a00c8a00c9300ca600cb900cd500d0400d1300d1500d2400d2700d3000d3400d3500d3b00d3c00d4300d4900d4b00d5800d5900d5d00d5e00d6000d6100d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7200d7300d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d8598586⟩,
   ⟨1993,27720,10,1,3785622154136966,
      (0x86c0086e0086f0087100878008790087c0088100882008880088c0089e008a0008a1008a4008ad008b1008b4008b8008bd008bf008c1008cf008d5008dc008fc009150091a0091b0091e009250092b00933009390093a0093c0093d0094a00954009640096500968009690098700995009970099b009af009b7009bb009c6009cc009d8009eb009ef009f100a0400a1900a2000a2300a2d00a3200a3f00a5b00a5e00a6800a6b00a6d00a7f00a8700aa600ab000ab900aba00abd00abf00ac900ad600ae800af600afe00b0300b1e00b2a00b5000b5600b5e00b6200b6500b6b00b7f00b8c00baf00bcc00bf700c1200c1a00c1b00c2000c2900c3800c4300c4a00c5f00c6600c6900c7100c7e00c8a00c9300c9400cc400cd100cd400cd500ced00cf000cf100cf500cfa00d0400d0b00d0c00d1700d1f00d2000d2700d3000d3100d3400d3b00d4000d4500d4900d4b00d5000d5100d5400d5600d5e00d5f00d6000d6400d6600d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d845158500d86 * 2^0 +
      0x8190082100823008260082a0083600841008440084a0084c00853008570085b00860 * 2^3200)⟩,
   ⟨2003,2520,11,1,3481275769,
      0x81900866008900089c0089e008b1008ba008cd008d90091500927009360093c0093d0093e00986009870099500997009b5009b7009bf009cf009df009e0009e2009fd009fe00a0300a0c00a1900a1c00a2300a3f00a4600ac400ad700b1c00b2f00b3300b4c00b5000b5e00b5f00b9300b9900bb100bb800bbb00bc000bc400bcc00bcf00bd700c0600c0f00c1200c1a00c1d00c2200c4a00c5c00c6100c8a00c8d00c9300ca600cb900cd500cf200d0400d0c00d1300d1500d2400d2900d3400d3b00d3c00d4b00d4d00d5600d5800d5900d5e00d6000d6100d6800d6900d6c00d6d00d6f00d7000d7100d7300d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d858ed86⟩,
   ⟨2081,2520,10,1,3979888838216697007494,
      0x820008220086b0089e008b100915009250093d0094a0098700997009b7009bb009d4009dc009fd00a1c00a4600ae800af200b2a00b3300b4700b4800b5000b5e00b9900bc000bcf00c0600c1200c1a00c1b00c2200c4300c4a00c8900ce600cf000d0200d0900d1500d1f00d3000d3c00d5900d5e00d6400d6f00d7100d7d00d7f12584⟩,
   ⟨2099,420,5,1,2588253991488902,
      0x85e0086a008780087e0089e008bd009090091e00924009270092a00933009360093a0093d0093e00942009640098700995009bb009bf009c5009e0009e2009ed00a0300a1900a2300a3f00a7200ab000afd00b0300b1c00b4c00b5000b5e00b7f00bb800bcf00bf400bf700c1b00c3300c4300c4a00c7e00c8900c9100c9300c9400ca600cd500cda00ce600cf000cf200cf600cf900d0900d1f00d3400d3500d3c00d4300d4500d4600d4900d5600d5800d5900d5d00d5e00d6000d6200d6300d6400d6500d6800d6d00d7100d7200d7300d7400d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d8567586⟩,
   ⟨2113,420,11,1,3174042941,
      0x830008e1009360098700995009ce00a1900a2300b1000bb800ca600d3400d6800d7300d7c00d7e00d8300d8526586⟩,
   ⟨2243,420,2,1,3795517768224134,
      2530⟩,
   ⟨2377,27720,11,1,3979888831619627240838,
      0x848008d20093c0099500a1900a5b00a8700af200b4800bb100bcc00bd700cd500ce000cf500cfd00d1300d4400d4900d5d00d6000d6e00d7000d7a00d810d583⟩,
   ⟨2551,420,2,1,3795517768224134,
      3544908939263274364469672581505426806336967041479464382627847533⟩,
   ⟨2801,60,10,1,3979888838216697007494,
      2828120215532034073987⟩,
   ⟨3089,27720,5,1,3081768060,
      0x81c008a0008bc008c1008cf008da0093600940009650097d00995009bb009eb00a0900b1600b4c00bb800c4700c6e00cda00d4300d5d0b581⟩,
   ⟨3169,2520,11,1,3979888831619627240838,
      2599248824636782⟩,
   ⟨3217,2520,5,1,3623636062506855714182,
      0x82a00836008400084a00879008bf008c6009070091e00924009330094a0098700995009ae009b7009bb009c5009d5009ed00a2300a2d00a9400aba00b0300b2a00b5000b5e00b7f00b9400baa00c1a00c1b00c4300c4a00c7e00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5600d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨3299,2520,2,1,3795517768224134,
      (0x8980089e008a9008ab008b1008b9008ba008bd008bf008ff009150091e00924009250092700933009360093a0093c0093d0093e0094a0095200964009870099500997009b5009b7009bb009bf009c5009dc009df009e0009e2009ed009f6009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600ab000aba00ad700ae800af200b0300b1c00b2a00b2f00b3300b4700b4800b4c00b5000b5800b5e00b5f00b7f00b8700b9300b9900bb100bb800bbb00bc000bcb00bcc00bcf00bd700bf700bfb00c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c8c00c9000c9300c9400ca600cb900cc400cd500cda00ce600ce700ce800cf000cf200d0400d0900d0b00d1300d1500d1f00d2400d2700d2800d3000d3300d3400d3b00d3c00d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d700257100d7300d7400d7500d7600d7700d7800d7a00d7b05d7c0257d08d7e055810958344d86 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c00873008780087900890 * 2^3200)⟩,
   ⟨3571,2520,10,1,2913996153,
      2573959401837932⟩,
   ⟨3637,2520,10,1,3737243642514822,
      3331186156389397006268993776694611058689314958081292889305924988⟩,
   ⟨3659,420,10,1,3795517768224134,
      0x84600878008800089e008af008bd008d600902009360093a0093d009730097a00987009950099a009e0009e200a0300a1900a2300a3f00b1c00b4c00b5000b5e00bb800bcf00c4600c4a00c9300ca600cd500ce700d1900d2800d2b00d3400d3c00d4700d5800d5900d5e00d6000d6800d6d00d7000d7300d7400d7500d7700d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d854e586⟩,
   ⟨3739,420,2,1,3795517768224134,
      0x878008bd008d4009360098700995009e000a0300a1900a2300aa900b1c00bb800bc400bcf00ca600cd500cef00d3400d3c00d5800d5900d6000d6800d6c00d7100d7300d7400d7c00d7e00d7f00d8300d853a586⟩,
   ⟨3779,420,10,1,3795517768224134,
      0x85e0086a008780087e0089e008bd009090091e00924009270092a00933009360093a0093d0093e00942009640098700995009bb009bf009c5009e0009e2009ed00a0300a1900a2300a3f00a7200ab000afd00b0300b1c00b4c00b5000b5e00b7f00bb800bcf00bf400bf700c1b00c4300c4a00c7e00c8500c8900c9100c9300c9400ca600cd500cda00ce600cf000cf200cf600cf900d0900d1f00d3400d3500d3c00d4300d4500d4600d4900d5600d5800d5900d5d00d5e00d6000d6200d6300d6400d6500d6800d6d00d7100d7200d7300d7400d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d8567586⟩,
   ⟨3881,27720,5,1,4375934051248394261028427516628358,
      (0x84c00853008570085b008600086c0086e0086f00878008790088100882008880088c0089a0089e008a0008a1008a4008ad008b1008b4008bd008bf008c1008cf008d5008dc008fc009150091a0091b0091e009250092b00933009390093a0093c0093d0094a0094e00954009640096500968009690098700995009970099b009af009b7009bb009c6009d8009eb009f100a0400a1900a2000a2300a2d00a3200a3f00a5b00a5e00a6800a6b00a6d00a7f00a8700aa600ab000ab900aba00abd00abf00ac900ad600ae800af600b0300b1e00b2a00b5000b5e00b6200b6500b6b00b7f00b8c00bcc00bf700c1200c1a00c1b00c2000c2900c3800c4300c4a00c5f00c6600c6900c7100c7e00c8a00c9300c9400c9c00cc400cd100cd400cd500ced00cf000cf500cfa00d0400d0b00d0c00d1400d1700d1f00d2000d2700d3000d3100d3400d3b00d4000d4500d4900d4b00d5000d5100d5400d5600d5e00d5f00d6000d6400d6600d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d845458500d86 * 2^0 +
      0x806008090081000812008190082100823008260082a00836008440084a * 2^3200)⟩,
   ⟨4099,420,10,1,2568,
      0x80f008190081e00820008380083c0086b008780089e008bd008c8008ec0091d0091e009240092700933009360093a0093d0093e0094a0096400983009870098b00995009a7009bb009bf009c4009c5009d4009e0009e2009ed00a0300a1900a2300a3f00aa400ab000ab200aed00b0300b0f00b1c00b2a00b4000b4c00b5000b5e00b7500b7f00ba100bb800bc300bcf00be600bf700c1b00c2d00c4300c4a00c5500c7e0148600c8900c9300c9400c9e00ca600cc500cca00cd500cd800cda00ce600cf000cf200d0400d0900d1f00d2d00d3400d3c00d4300d4500d4900d4c00d4d00d5500d5600d5700d5800d5900d5b00d5d00d5e00d6000d6100d6300d6400d6500d6800d6900d6b00d6d00d6e00d7300d7400d7500d7600d7700d7a00d7b03d7c02d7d01d7e0457f05d8003d81085831258417d8525586⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem group3_ok : ∀ c ∈ group3, c.Valid risk := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def group4 : List Case :=
  [⟨4271,2520,5,1,4375934051248394261028427516628358,
      0x8190082b00879008900089e008ba008bf00915009360093c0093d0098700995009b5009b7009df009e0009e2009fd009fe00a0300a1900a2300a2d00a3f00aba00ad700b1c00b2f00b3300b4700b4c00b5000b5e00b5f00b9300b9900bb100bb800bbb00bc000bcc00bcf00bd700c0600c1200c1a00c1d00c2200c4a00c9300c9b00ca600cb900cc400cd500d0400d0b00d1300d1500d2400d3000d3400d3500d3b00d3c00d4b00d4d00d5400d5500d5800d5900d5d00d5e00d5f00d6000d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7200d7300d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d8598586⟩,
   ⟨5101,420,10,1,3180,
      3380688609374307980031654912476946646058051286310915677549⟩,
   ⟨5419,60,10,1,3461352825,
      0x9270093e00995009bf00c4a00cf200d5600d5e00d6000d6800d7c00d7f00d8100d8300d8400d8514d86⟩,
   ⟨5659,2520,5,1,2396,
      (0x86c0087800879008900089e008a6008a9008ab008b1008b9008ba008bd008bf008ee009150091e00924009250092700933009360093a0093c0093d0093e0094a00964009870099500997009b5009b7009bb009be009bf009c5009d3009dc009df009e0009e2009ed009fd00a0300a0e00a1300a1900a1c00a2300a2d00a3a00a3f00a4600aab00ab000aba00ad700ae800af200b0300b1c00b1d00b2a00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9200b9300b9900bb100bb800bbb00bc000bcc00bcf00bd700bea00bf700c0600c1200c1a00c1b00c1d00c2200c2f00c4300c4a00c6e00c7e00c8900c8a00c9000c9300c9400ca600cb700cb900cc400cd500cda00ce600cf000cf200d0400d0900d0b00d1300d1500d1f00d2400d2500d270152a00d3000d3400d3b00d3c00d4300d4500d4700d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6b00d6c00d6d00d6e00d6f00d7000d7100d7300d7400d7500d7600d7700d7800d7a00d7b20d857dd86 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c00853 * 2^3200)⟩,
   ⟨6131,420,5,1,3969512535879142362502,
      0x85e0086a008780087e0089e008bd009090091e00924009270092a00933009360093a0093d0093e00942009640098700995009bb009bf009c5009e0009e2009ed00a0300a1900a2300a3f00a7200ab000afd00b0300b1c00b4c00b5000b5e00b7f00bb800bcf00bf700c1b00c3300c4300c4a00c7e00c8500c8900c9100c9300c9400ca600cd500cda00ce600cf000cf200cf600cf900d0900d1f00d3400d3500d3c00d4300d4500d4600d4900d5600d5800d5900d5d00d5e00d6000d6200d6300d6400d6500d6800d6d00d7100d7200d7300d7400d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d8567586⟩,
   ⟨6143,2520,5,1,3632790037876102,
      (0x8bd008bf008e8008f3009150091e00924009250092700933009360093a0093c0093d0093e0094a00964009870099500997009b5009b7009bb009bf009c5009dc009df009e0009e2009ed009fd009fe00a0300a0e00a1900a1c00a2300a2d00a3a00a3f00a4600a8800ab000ab200ab400aba00ad700ae800aed00af200b0300b1c00b2300b2a00b2f00b3300b4000b4200b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900bb100bb800bbb00bc000bc200bcc00bcf00bd500bd700bf700c0600c1200c1a00c1b00c1d00c2200c3700c4300c4a00c6e00c7e00c8600c8900c8a00c9000c9300c9400ca600cb900cc400cd500cd700cda00ce600ce800cf000cf200cfb00d0400d0900d0b00d0c00d1300d1500d1f00d2400d2700d3000d3400d3b00d3c00d3e00d4000d4200d4300d4500d4900d4b0154d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6b00d6c00d6d00d6e00d6f00d7000d7100d7300d7400d7500d7600d7700d7800d7a00d7b0457c02d7d05d800958383d86 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c008730087800879008900089e008a2008a9008ab008b1008b9008ba * 2^3200)⟩,
   ⟨7523,27720,2,1,3795517768224134,
      0x821008440084a00857008600087900882008880088c008900089e008a0008a1008a4008ad008b1008ba008bf008cf008d5008fc009150091e009270092b00933009390093c0093d0093e0094a0095400965009680096900987009970099b009af009b7009bb009bf009c6009d8009eb009f100a2000a2d00a3200a5e00a6800a7f00aba00abd00abf00ad600af600afe00b0e00b1e00b5000b5600b5e00b6500b6b00b7f00b8c00baf00bcc00c1200c1b00c4300c4a00c8900c9300cb900ced00cf100cf500d1700d2000d3000d3400d3b00d4000d5100d5400d5e00d6b00d6f00d7300d7700d8032d8500d86⟩,
   ⟨7793,2520,5,1,3969512535879142362502,
      3110396499259926632342883909370471523709⟩,
   ⟨8011,27720,5,1,3977582986411388194182,
      3027244399⟩,
   ⟨8089,2520,5,1,3938383655254757494150,
      (0x8ba008bd008bf008c9009150091e0092400925009270093100933009360093a0093c0093d0093e0094a009640096e009870099500997009a9009b5009b7009bb009bf009c3009c5009d1009dc009df009e0009e2009ed009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600aa500ab000aba00ad700ae800af200b0300b1700b1c00b2000b2a00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900ba400bb100bb800bbb00bc000bcb00bcc00bcf00bd700bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c9000c9300c9400ca300ca600cb900cc400cd500cda00ce600ce800cee00cf000cf200d0300d0400d0900d0b00d1300d1500d1f00d2400d2700d3000d3300d3400d3b00d3c00d4300d4500d4600d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d740357500d7600d7700d7800d7a00d7b0557c0257d09d7e0a581095830e58515586 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c008730087800879008900089e008a9008ab008b0008b1008b9 * 2^3200)⟩,
   ⟨8647,2520,11,1,3260465798451294129542,
      3289556715557494642513112903718247⟩,
   ⟨9103,27720,10,1,3619704198,
      0x8080080d008110082000822008260082d00844008480084c0084d00850008570085b0086b0086f008880088c0089e0089f008a0008a1008ad008b1008cf008d2008fe0090c009150091b0091c00925009390093d009400094a00965009870098e00997009b7009bb009c6009d4009dc009fd00a0100a1c00a2f00a3600a4200a4600a5b00a6700a6d00a7d00a7f00a8700ab600abd00ad600add00ae800af200afe00b2a00b3300b4800b5000b5600b5900b5e00b8900b9900ba800baf00bbe00bc000c0600c1200c1a00c1b00c2200c2900c4300c4a00c8900c9000c9600ce600cf000cfa00d0200d0900d1500d1600d1f00d3000d3600d3c00d5500d5900d5e00d6400d6f00d7100d7600d7d00d7f24d84⟩,
   ⟨9431,2520,5,1,4375934051248394261028427516628358,
      0x82a00836008400084a00879008bf008c600907009150091e00924009330093c0094a0098700995009ae009b7009bb009c5009d5009ed00a2300a2d00a9400aba00b0300b2a00b5000b5e00b7f00b9400bcc00c1200c1a00c1b00c4300c4a00c7e00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5600d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨10271,2520,10,1,3431,
      0x820008220086b0089e008b1008c800915009250093d0094a0098700997009b7009bb009d4009dc009fd00a1c00a4600ae800af200b2a00b3300b4700b4800b5000b5e00b9900bc000bcf00c0600c1200c1a00c1b00c2200c4300c4a00c8900ce600cf000d0200d0900d1500d1f00d3000d3c00d5900d5e00d6400d6f00d7100d7d00d7f12584⟩,
   ⟨11243,2520,11,1,2738192368959027694982,
      0x82a00836008400084a00879008bf008c6009070091e00924009330093c0094a0098700995009ae009b7009bb009c5009d5009ed00a2300a2d00a9400aba00b0300b2a00b5000b5e00b7f00baa00bcc00c1a00c1b00c4300c4a00c7e00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5600d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨11317,2520,5,1,3372907016613648116569099654,
      (0x8530086c0087800879008900089e008a6008a9008ab008b1008b9008ba008bd008bf008ee009150091e00924009250092700933009360093a0093c0093d0093e0094a00964009870099500997009b5009b7009bb009be009bf009c5009d3009dc009df009e0009e2009ed009fd00a0300a0e00a1300a1900a1c00a2300a2d00a3a00a3f00a4600aab00ab000aba00ad700ae800af200b0300b1c00b1d00b2a00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900bb100bb800bbb00bc000bcc00bcf00bd700bea00bf700c0600c1200c1a00c1b00c1d00c2200c2f00c4300c4a00c6e00c7e00c8900c8a00c9000c9300c9400ca600cb700cb900cc400cd500cda00ce600cf000cf200d0400d0900d0b00d1300d1500d1f00d2400d2500d270152a00d3000d3400d3b00d3c00d4300d4500d4700d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6b00d6c00d6d00d6e00d6f00d7000d7100d7300d7400d7500d7600d7700d7800d7a00d7b20d857dd86 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c * 2^3200)⟩,
   ⟨11807,420,5,1,3358,
      0x9270093e00987009bf009e000a0300ac000b1c00bcf00c4300cf200d1f00d3c00d5600d7b0357f⟩,
   ⟨12739,420,11,1,2487225721,
      0x86a0087800898008bd008ff009360098700995009c1009e0009e200a0300a1900a2300a7200b1c00b4c00b5000b5e00bb800bcf00c0600c4a00c9300ca600cd500d3400d3c00d4d00d5800d5900d5e00d6000d6300d6500d6800d7100d7300d7800d7c00d7e00d7f00d8300d8400d8544d86⟩,
   ⟨14401,2520,10,1,3374,
      (0x8790088d00890008910089d0089e008a9008ab008b1008b5008b9008ba008bd008bf009150091e00924009250092700933009360093a0093c0093d0093e0094a009640096a009870099500997009b5009b7009bb009bf009c5009dc009df009e0009e2009ed009fd009fe00a0300a0e00a1900a1c00a2300a2d00a3800a3a00a3f00a4600ab000aba00ad700ae800af200af700b0300b1c00b2a00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900bb100bb800bbb00bc000bcc00bcf00bd700beb00bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c4e00c6000c6e00c7e00c8900c8a00c9000c9300c9400ca600cac00cb900cc400cd500cda00ce600cea00cf000cf200cf500d0400d0900d0e00d1200d1300d1500d1d00d1f00d2400d2700d3000d3300d3400d3b00d3c00d430154500d4900d4b00d4d00d5000d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d7400d7500d7600d7700d7800d7a00d7b8fd86 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c00878 * 2^3200)⟩,
   ⟨17293,2520,11,1,3196403846949917758915104134,
      3137165751989016818335356263⟩,
   ⟨20149,2520,10,1,10559713302289798,
      0x82a00836008400084a00879008bf008c6009070091e00924009330094a0098700995009ae009b7009bb009c5009d5009ed00a2300a2d00a9400aba00b0300b2a00b5000b5e00b7f00b9400baa00c1a00c1b00c4300c4a00c7e00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5600d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨20809,27720,10,1,3614098349641094,
      0x848008fe0094a0096800969009d800a3200ab200aed00c1300c7a00d7405d80⟩,
   ⟨21019,27720,5,1,2290,
      0x81c008a0008bc008c1008cf008da0093600940009650097d00995009bb009eb00a0900a7700b1600b4c00bb800c4700c6e00cda00d4300d5d0b581⟩,
   ⟨23669,420,10,1,3431,
      2378⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem group4_ok : ∀ c ∈ group4, c.Valid risk := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def group5 : List Case :=
  [⟨24571,2520,10,1,3207613830,
      (0x8ba008bd008bf008e8008f3009150091e00924009250092700933009360093a0093c0093d0093e0094a00964009870099500997009b5009b7009bb009bf009c5009dc009df009e0009e2009ed009fd009fe00a0300a0e00a1900a1c00a2300a2d00a3a00a3f00a4600a8800ab000ab200ab400aba00ad700ae800aed00af200b0300b1c00b2a00b2f00b3300b4000b4200b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900bb100bb800bbb00bc000bc200bcc00bcf00bd500bd700bf700c0600c1200c1a00c1b00c1d00c2200c3700c4300c4a00c6e00c7e00c8600c8900c8a00c9000c9300c9400ca600cb900cc400cd500cd700cda00ce600ce800cf000cf200cfb00d0400d0900d0b00d0c00d1300d1500d1f00d2400d2700d3000d3400d3b00d3c00d3e00d4000d4200d4300d4500d4900d4b0154d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6b00d6c00d6d00d6e00d6f00d7000d7100d7300d7400d7500d7600d7700d7800d7a00d7b0457c02d7d05d800958383d86 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c008730087800879008900089e008a2008a9008ab008b1008b9 * 2^3200)⟩,
   ⟨30091,27720,10,1,3025,
      0x821008260084a00857008790088200888008a1008a4008bf008cf0092b0094a0096900987009af009bb009c6009eb009f100a2d00a5e00a7f00aba00abd00abf00af600b0000b2a00b5000b6500b6b00b7f00c2900c4300c4a00c6900c7100c7e00c9300c9900cf000cf500d0800d0c00d1700d1f00d2000d3000d3400d4000d4b00d5100d5400d5e00d6400d6600d6900d6b00d6d00d6f00d7300d7600d7700d7800d7a00d7d00d7e00d8000d8432d8500d86⟩,
   ⟨36833,420,5,1,2307878526406022,
      0x86a00936009870099500a1900a2300bb800ca600d3400d7300d7800d7c00d7e00d7f00d8300d8522586⟩,
   ⟨41617,27720,5,1,3125573994506930376070,
      3572196632572481934904472180684126621503165266626808960753868329737600⟩,
   ⟨53299,27720,5,1,2196769077,
      0x81c008a0008bc008c1008cb008cf008da0093600940009650097d00995009bb009eb00a0900b1600b4c00bb800c4700c6e00cda00d4300d5d0b581⟩,
   ⟨70841,420,11,1,3970665457383749209478,
      0x9270093e00987009bf009e000a0300b1c00bcf00c4300cf200d1f00d3c00d5600d7b0357f⟩,
   ⟨79903,420,2,1,3619704198,
      0x85e0086a008780087e0089e008bd009090091e009270092a00933009360093a0093d0093e00942009640098700995009bb009bf009c5009e0009e2009ed00a0300a1900a2300a3f00a7200ab000afd00b0300b1c00b4c00b5000b5e00b7f00bb800bcf00bf400bf700c1b00c3300c4300c4a00c7e00c8500c8900c9100c9300c9400ca600cd500cda00ce600cf000cf200cf600cf900d0900d1f00d3400d3500d3c00d4300d4500d4600d4900d5600d5800d5900d5d00d5e00d6000d6200d6300d6500d6800d6d00d7100d7200d7300d7400d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d8567586⟩,
   ⟨81343,2520,5,1,3133,
      0x81900890008ba009270093e00995009bb009bf00cb900cf000d0400d750457c⟩,
   ⟨83233,27720,10,1,2326,
      3406712181637269911674949818309904691222348874452344928653565312⟩,
   ⟨113171,2520,5,1,3632790037876102,
      0x82a00836008400084a0087800879008bd008bf008c6009070091e00924009330093a0094a009640098700995009ae009b7009bb009c5009d5009ed00a2300a2d00aba00b0300b2a00b5000b5e00b7f00b9400bf700c1a00c1b00c4300c4a00c7e00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5600d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨168151,27720,5,1,3977582986411388194182,
      0x81c008a0008bc008c1008cf008da0093600940009650097d00995009bb009eb00a0900b1600b4c00bb800c4700c6e00cda00d4300d5d0b581⟩,
   ⟨175897,2520,10,1,2143,
      (0x8380083c0084a0084c008530086c0087800879008900089e008a9008ab008b1008b9008ba008bd008bf009150091e00924009250092700933009360093a0093c0093d0093e0094a0096400982009870099500997009b5009b7009bb009bf009c5009dc009df009e0009e2009ed009fd009fe00a0300a0e00a1900a1c00a2300a2700a2d00a3a00a3f00a4600a4800a5600ab000aba00ad700ae800af200b0300b1c00b2a00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9600b9900bb100bb800bbb00bc000bcc00bcf00bd700bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8100c8900c8a00c9000c9300c9400ca600cb900cc400cd500cd900cda00ce600cf000cf200d0400d0900d0b00d1300d1500d1f00d2400d2700d2a00d3000d3400d3b00d3c00d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d730357400d7500d7600d7700d7800d7a00d7b02d7d0ad8319586 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836 * 2^3200)⟩,
   ⟨178481,12,10,1,3418,
      5034877946420139335982167782297225649641595377595782⟩,
   ⟨226871,27720,10,1,3358,
      0x81800857008690089f009d8009dc00ac900b1e00b5a00bcf00c2000c3800d0200d0c00d1900d3c00d5600d6900d7b06d7f⟩,
   ⟨256129,2520,5,1,3041,
      (0x9360093a0093c0093d0093e0094a009640096e0097f00987009940099500997009b5009b7009bb009bf009c5009c8009d2009dc009df009e0009e2009ed009f3009fc009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600a7800a8a00a8b00a9100a9e00aa500ab000aba00acf00ad700ae800aea00af200b0300b1100b1300b1700b1c00b2000b2a00b2c00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900bb100bb800bbb00bc000bcb00bcc00bcf00bd700be200bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c8e00c9000c9300c9400ca600cb900cc400ccb00cd500cda00ce000ce600cf000cf200d0300d0400d0900d0b00d1300d1500d1f00d2400d2700d3000d3400d3b00d3c00d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d7400d7500d7600d770357800d7a00d7b0657c0257d03d7f0658008d830e5859d586 * 2^0 +
      0x80600807008080080c0080f0081000811008120081600817008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c0087800879008900089e008a9008ab008b1008b9008ba008bd008bf008e9009150091e0092000924009250092700933 * 2^3200)⟩,
   ⟨261031,2520,11,1,3708656340192646,
      (0x934009360093a0093c0093d0093e0094a0096400982009870099500997009b5009b7009bb009bf009c5009dc009df009e0009e2009ed009fd009fe00a0300a0e00a1900a1c00a2300a2700a2d00a3a00a3f00a4600a4800a4900a7400ab000ab200ab400aba00ad700ae800aed00aef00af200b0300b1200b1c00b2a00b2f00b3300b4000b4700b4800b4c00b5000b5e00b5f00b7200b7f00b9300b9600b9900ba000bb100bb800bbb00bc000bcc00bcf00bd700bd800bf700c0600c1200c1a00c1b00c1d00c2200c3700c4300c4a00c6e00c7500c7e00c8100c8600c8900c8a00c9000c9300c9400c9800ca600cb900cc400cd500cd900cda00ce600cef00cf000cf200d0400d0900d0b00d1300d1500d1b00d1f00d2400d2600d2700d3000d3400d3b00d3c00d4200d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6b00d6c00d6d00d6e00d6f00d7000d7100d730357400d7500d7600d7700d7800d7a00d7b0457c0457d0757e0657f05d800ad8319586 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c0087800879008900089e008a8008a9008ab008b1008b9008ba008bd008bf009150091e00924009250092700933 * 2^3200)⟩,
   ⟨282281,2520,2,1,3795517766126982,
      2697838960710554494322⟩,
   ⟨339769,27720,11,1,3979888831619627240838,
      0x80b008210082a0083600840008440084a008570085b008600086e0086f008790087f008810088200888008a0008a1008a4008b4008bf008c1008c6008cf008d5008dc008fc009070091b0092b009390093c0094a0095400965009680098700995009ae009af009bb009c6009d5009d8009ea009eb009f100a2000a2300a2900a2d00a3200a5e00a6800a6d00a7f00a9400aa600aba00abd00abf00ac900ad600af600b0300b1e00b2a00b5000b5e00b6b00b7f00b8c00b9400baa00bcc00c1b00c2000c2900c4300c4a00c6600c6900c7100c7e00c9300cc000cd100ced00cf000cf500cfa00d0c00d1700d1f00d2000d2700d2b00d3000d3100d3400d4000d4b00d5100d5400d5600d5e00d6000d6400d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d8448d8500d86⟩,
   ⟨362801,420,2,1,3795517760884102,
      0x85e0086a008780087e0089e008bd009090091e009270092a00933009360093a0093d0093e0094200946009640098700995009bb009bf009c5009e0009e2009ed00a0300a1900a2300a3f00a7200ab000afd00b1c00b4c00b5000b5e00b7f00bb800bcf00bf400bf700c1b00c3300c4300c4a00c7e00c8500c8900c9100c9300c9400ca600cd500cda00ce600cf000cf200cf600cf900d0900d1f00d3400d3500d3c00d4300d4500d4600d4900d5600d5800d5900d5d00d5e00d6000d6200d6300d6500d6800d6d00d7100d7200d7300d7400d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d8567586⟩,
   ⟨488021,27720,10,1,3358,
      0x80b008210082a0083600840008440084a00857008600086e008790087f008810088200888008a1008a4008b4008bf008c1008c6008cf008d5008dc008fc009070091a009270092b009390093e0094a0095400968009690097d00987009ae009af009b7009bb009bf009c6009d5009d8009ea009eb009f100a0400a2000a2600a2d00a3200a3e00a5e00a6800a6b00a7f00a9400aba00abd00abf00ac900ad600af600b1e00b2a00b6200b6500b6b00b7f00b8c00b9400baa00c1a00c2000c2900c4300c4a00c5f00c6900c7100c7e00c9300ca600cc000ced00cf000cf500d0c00d1700d1f00d2000d2100d2700d2b00d3000d3400d3b00d4000d4b00d5100d5400d5600d5e00d6400d6600d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d8448d8500d86⟩,
   ⟨522061,2520,11,1,3970665457383749209478,
      (0x93300934009360093a0093c0093d0093e0094a0096400982009870099500997009b5009b7009bb009bf009c5009dc009df009e0009e2009ed009fd009fe00a0300a0e00a1900a1c00a2300a2d00a3a00a3f00a4600a4800a4900a7400ab000ab200ab400aba00ad700ae800aed00aef00af200b0300b1200b1c00b2a00b2f00b3300b4000b4700b4800b4c00b5000b5e00b5f00b7200b7f00b9300b9600b9900ba000bb100bb800bbb00bc000bcc00bcf00bd700bd800bf700c0600c1200c1a00c1b00c1d00c2200c3700c4300c4a00c6e00c7500c7e00c8100c8600c8900c8a00c9000c9300c9400c9800ca600cb900cc400cd500cd900cda00ce600cef00cf000cf200d0400d0900d0b00d1300d1500d1b00d1f00d2400d2600d2700d3000d3400d3b00d3c00d4200d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6b00d6c00d6d00d6e00d6f00d7000d7100d730357400d7500d7600d7700d7800d7a00d7b0457c0457d0757e0657f05d800ad8319586 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c0087800879008900089e008a8008a9008ab008b1008b9008ba008bd008bf009150091e009240092500927 * 2^3200)⟩,
   ⟨583367,420,5,1,2392315917576975699334,
      3102421127482157741713844117023490057593⟩,
   ⟨732541,2520,10,1,2786,
      2966305255184440268245359595103613⟩,
   ⟨1378561,27720,10,1,3358,
      0x80b008210082a0083600840008440084a008570085b008600086e0086f008790087f008810088200888008a0008a1008a4008b4008bf008c1008c6008cf008d5008dc008fc009070091a0092b009390094a0095400965009680098700995009ae009af009b7009bb009c6009d5009d8009eb009f100a0400a2000a2900a2d00a3200a3e00a5e00a6800a6b00a7f00a9400aa600aba00abd00abf00ac900ad600af600b1e00b2a00b5000b5e00b6200b6b00b7f00b8c00b9400baa00c1a00c1b00c2000c2900c4300c4a00c5f00c6600c6900c7100c7e00c9300cd100ced00cf000cf500d0c00d1700d1f00d2000d2100d2700d3000d3400d3b00d4000d4b00d5100d5400d5600d5e00d6000d6400d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d8448d8500d86⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem group5_ok : ∀ c ∈ group5, c.Valid risk := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def group6 : List Case :=
  [⟨1856069,2520,10,1,3431,
      0x82a00836008400084a00879008b1008bf008c6009070091e00924009330093c0094a009870099500997009ae009b7009bb009c5009ed00a2300a2d00a9400aba00b0300b2a00b5000b5e00b7f00b9400baa00bcc00c1a00c1b00c4300c4a00c7e00c8a00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5600d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨1857829,2520,10,1,3374,
      0x820008220086b0089e008b100915009250093d0094a0098700997009b7009bb009c5009dc009ed009fd00a1c00a4600ae800af200b2a00b3300b4700b4800b5000b5e00b9900bc000bcf00c0600c1200c1a00c1b00c2200c4300c4a00c8900ce600cf000d0200d0900d1500d1f00d3000d3c00d5900d5e00d6400d6f00d7100d7600d7d00d7f12584⟩,
   ⟨2796203,60,5,1,3861137914446098746758,
      0x9270093e00995009bf00a7200c4a00cf200d5600d5e00d6000d6300d7500d7800d7b00d7c00d7f00d8000d8100d8300d8400d8516d86⟩,
   ⟨3500201,420,11,1,2203060430,
      2958699347955984449948993210819961⟩,
   ⟨3691019,2520,10,1,3795517768224134,
      0x82a00836008400084a00879008bf008c600907009150091e00924009330093c0094a0098700995009b7009bb009c5009d5009ed00a2300a2d00a9400aba00b0300b2a00b5000b5e00b7f00b9400baa00bcc00c1200c1a00c1b00c4300c4a00c7e00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨5063713,2520,10,1,3917631068171834248582,
      (0x8b1008b9008ba008bd008bf008c9009150091e0092400925009270093100933009360093a0093c0093d0093e0094a009640096e009870099500997009b5009b7009bb009bf009c3009c5009d1009dc009df009e0009e2009ed009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600aa500ab000aba00ad700ae800af200b0300b1700b1c00b2000b2a00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900ba400bb100bb800bbb00bc000bcb00bcc00bcf00bd700bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c9000c9300c9400ca300ca600cb900cc400cd500cda00ce600ce800cee00cf000cf200d0300d0400d0900d0b00d1300d1500d1f00d2400d2700d3000d3300d3400d3b00d3c00d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d740357500d7600d7700d7800d7a00d7b0557c0257d09d7e0a581095830e58515586 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c008730087800879008900089e008a9008ab008b0 * 2^3200)⟩,
   ⟨6385987,27720,5,1,2385398388549334617478,
      0x80b0082100840008440084a00857008600086e00878008790087f008810088200888008a1008a4008b4008bd008bf008c1008c6008cf008d5008dc008fc009070091b0091e0092b00933009390093a0094a009540096400968009690098000987009ae009af009b7009bb009c6009d5009d8009ea009eb009f100a2000a2900a2d00a3200a3e00a5e00a6800a7f00a9400aba00abd00abf00ac900ad600af600b1e00b2a00b5000b6500b6b00b7f00b8c00b9400baa00bf700c1a00c2000c2900c4300c4a00c6900c7100c7e00c9300c9400cc000ced00cf000cf500d0c00d1700d1f00d2000d2100d2700d2b00d3000d3100d3400d3b00d4000d4400d4500d4b00d5100d5400d5600d5e00d6400d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d8448d8500d86⟩,
   ⟨9170881,2520,5,1,3938383655254757494150,
      (0x93d0093e00942009460094a009640096e00981009870099500997009a6009b5009b7009bb009bf009c1009c5009c7009dc009df009e0009e2009ed009fb009fd009fe00a0300a0e00a1900a1c00a2300a2d00a3a00a3f00a4600a7200aa500ab000aba00ad700ae800af200afd00b0300b1700b1c00b2000b2a00b2f00b3300b3f00b4700b4800b4c00b5000b5e00b5f00b7f00b8700b9300b9800b9900b9a00bae00bb100bb800bbb00bc000bcc00bcf00bd700bf400bf700c0600c0900c1200c1a00c1b00c1d00c2200c3300c4300c4a00c6e00c7e00c8500c8900c8a00c9000c9300c9400ca600cb500cb900cc400cd500cda00ce600cf000cf100cf200cf600cf900d0300d0400d0900d0b00d0e00d1300d1500d1f00d2400d2700d3000d3400d3500d3b00d3c00d4300d4500d4600d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6300d640256500d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d7400d7500d7600d7700d7800d7a00d7b06d7e0757f0ad840e585ced86 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530085e0086a0086c00878008790087e00890008980089e008a9008ab008b1008b9008ba008bd008bf008ff00909009150091e0092400925009270092a00933009360093a0093c * 2^3200)⟩,
   ⟨9753949,27720,10,1,3389,
      3409806219030746636388585532633263143031912275892113524090⟩,
   ⟨12771973,27720,5,2,4173215913810224152652561798,
      0x80b0082100840008440084a00857008600086e00878008790087f008810088200888008a1008a4008b4008bd008bf008c1008c6008cf008d5008dc008fc009070091b0091e0092b00933009390093a0094a0095400964009680096900987009ae009af009b7009bb009c6009d5009d8009ea009eb009f100a2000a2900a2d00a3200a3e00a5e00a6800a7f00a9400aba00abd00abf00ac900ad600af600b1e00b2a00b5000b6500b6b00b7f00b8c00b9400baa00bf700c1a00c2000c2900c4300c4a00c6900c7100c7e00c9300c9400cc000ced00cf000cf500d0c00d1700d1f00d2000d2100d2700d2b00d3000d3100d3400d3b00d4000d4400d4500d4b00d5100d5400d5600d5e00d6400d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d8448d8500d86⟩,
   ⟨12806449,2520,10,1,3184,
      (0x933009360093a0093c0093d0093e0094a009640096e00987009940099500997009b5009b7009bb009bf009c5009c8009d2009dc009df009e0009e2009ed009f3009fc009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600a7800a8a00a8b00a9100a9e00aa500ab000aba00acf00ad700ae800aea00af200b0300b1100b1300b1700b1c00b2000b2a00b2c00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900bb100bb800bbb00bc000bcb00bcc00bcf00bd700be200bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c8e00c9000c9300c9400ca600cb900cc400ccb00cd500cda00ce000ce600cf000cf200d0300d0400d0900d0b00d1300d1500d1f00d2400d2700d3000d3400d3b00d3c00d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d7400d7500d7600d770357800d7a00d7b0657c0257d03d7f0658008d830e5859d586 * 2^0 +
      0x80600807008080080c0080f0081000811008120081600817008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c0087800879008900089e008a9008ab008b1008b9008ba008bd008bf008e9009150091e00920009240092500927 * 2^3200)⟩,
   ⟨28792661,2520,10,1,2636,
      2572860323276146⟩,
   ⟨29010221,27720,5,1,4375934051248394261028427516628358,
      0x8080080d008110082000822008260082d00844008480084c0084d00850008570085b0086b0086f008880088c0089e0089f008a0008a1008ad008b1008cf008d2008fe0090c009150091b0091c00925009390093d009400094a009650098e00997009b7009bb009c6009d4009dc009fd00a0100a1c00a2f00a3600a4200a4600a5b00a6700a6d00a7d00a7f00a8700ab600abd00ad600add00ae800af200afe00b2a00b3300b4800b5000b5600b5900b5e00b8900b9900ba800baf00bb000bbe00bc000c0600c1200c1a00c1b00c2200c2900c4a00c8900c9000c9600ce600cf000cfa00d0200d0900d1500d1600d1f00d3000d3600d3c00d5500d5900d5e00d6400d6f00d7100d7600d7d00d7f24d84⟩,
   ⟨39449441,2520,5,1,4164753428461235723559783814,
      (0x873008780087900890008980089e008a9008ab008b1008b9008ba008bd008bf008ff009150091e00924009250092700933009360093a0093c0093d0093e0094a00964009870099500997009b5009b7009bb009bf009c5009dc009df009e0009e2009ed009f6009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600ab000aba00ad700ae800af200b0300b1c00b2a00b2f00b3300b4700b4800b4c00b5000b5800b5e00b5f00b7f00b8700b9300b9900bb100bb800bbb00bc000bcb00bcc00bcf00bd700bf700bfb00c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c9000c9300c9400ca600cb900cc400cd500cda00ce600ce800cf000cf200d0400d0900d0b00d1300d1500d1f00d2400d2700d3000d3300d3400d3b00d3c00d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d700257100d7300d7400d7500d7600d7700d7800d7a00d7b05d7c0257d0457e055810958344d86 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c * 2^3200)⟩,
   ⟨73285801,420,10,1,3431,
      0x85e0086a008780087e0089e008bd009090091e009270092a00933009360093a0093d0093e00942009640098700995009bb009bf009c5009e0009e2009ed00a0300a1900a2300a3f00a7200ab000afd00b0300b1c00b4c00b5000b5e00b7f00bb800bcf00bf400bf700c1b00c3300c4300c4a00c7e00c8500c8900c9100c9300c9400ca600cd500cda00ce600cf000cf200cf600cf900d0900d1f00d3400d3500d3c00d4300d4500d4600d4900d5600d5800d5900d5d00d5e00d6000d6200d6300d6500d6800d6d00d7100d7200d7300d7400d7500d7600d7700d7800d7a00d7b00d7c00d7d00d7e00d7f00d8000d8100d8300d8400d8567586⟩,
   ⟨85969831,2520,10,1,3202370950,
      0x85e008790087e00890008a9008b1008ba008bf00909009150092a00936009870099500997009e0009fd009fe00a0300a0e00a1900a1c00a2300a3a00a4600a7200ad700b1c00b5f00bb800bbb00bc000bd700bf400c1200c1d00c2200c3300c8500c8a00ca600cb900cc400cd500d0b00d1500d2400d2700d3400d3c00d5800d6000d6100d6300d6800d6c00d7000d7100d7300d7600d7800d7c00d7e00d7f00d8300d8567586⟩,
   ⟨171939661,2520,5,1,4375934051248394261028427516628358,
      0x85e008780087e00890008b1008ba008bd009090091500927009360093a0093e00964009870099500997009b7009bf009e0009fd00a0300a1900a2300ad700b1c00b3300b9900bb800bc000bcf00bf400bf700c0600c1200c2200c3300c8500c8a00ca600cb900cd500cf200d1500d2700d3400d3b00d3c00d4d00d5600d5800d5900d6000d6100d6800d6c00d7100d7300d7400d7600d7800d7c00d7e00d7f00d8300d8567586⟩,
   ⟨256128979,2520,10,1,2464,
      (0x933009360093a0093c0093d0093e0094a009640096e00987009940099500997009b5009b7009bb009bf009c5009c8009d2009dc009df009e0009e2009ed009f3009fc009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600a7800a8a00a8b00a9100a9e00aa500ab000aba00acf00ad700ae800aea00af200b0300b1100b1300b1700b1c00b2000b2a00b2c00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900bb100bb800bbb00bc000bcb00bcc00bcf00bd700be200bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c8e00c9000c9300c9400ca600cb900cc400ccb00cd500cda00ce000ce600cf000cf200d0300d0400d0900d0b00d1300d1500d1f00d2400d2700d3000d3400d3b00d3c00d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d7400d7500d7600d770357800d7a00d7b0657c0257d03d7f0658008d830e5859d586 * 2^0 +
      0x80600807008080080c0080f0081000811008120081600817008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c0087800879008900089e008a9008ab008b1008b9008ba008bd008bf008e9009150091e009240092500927 * 2^3200)⟩,
   ⟨634569679,2520,10,1,3619704198,
      0x85e008780087e00890008b1008ba008bd0091500927009360093a0093e00964009870099500997009b7009bf009e0009fd00a0300a1900a1c00a2300a4600a7200ad700b1c00b5e00bb100bb800bc000bf400bf700c1200c1a00c2200c8a00ca600cb900cd500cf200d1300d1500d2700d3400d3b00d3c00d5600d5800d6000d6100d6300d6800d6c00d7100d7300d7400d7600d7800d7c00d7e00d7f00d8300d8400d8567586⟩,
   ⟨657001381,2520,5,1,3443527002,
      0x82a00836008400084a00879008bf008c6009150091e00924009330093c0094a0098700995009b7009bb009c5009d5009ed00a2300a2d00a9400aba00b0300b2a00b4700b5000b5e00b7f00b9400baa00bcc00c1200c1a00c1b00c4300c4a00c7e00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨1068037759,420,10,1,3431,
      0x86a00878008980089e008bd009360093d0098700995009c1009e0009e200a0300a1900a2300a3f00a7200b1c00b4c00b5000b5e00bb800bcf00c0600c4a00c9300ca600cd500d3400d3c00d4d00d5800d5900d5e00d6000d6300d6500d6800d7100d7300d7800d7c00d7e00d7f00d8100d8300d8400d8544d86⟩,
   ⟨11888981537,27720,5,1,3280,
      0x81c008a0008bc008c1008cf008da0093600940009650097d00995009bb009eb00a0900b1600b4c00bb800c4700c6e00cda00d4300d5d0b581⟩,
   ⟨13094761817,2520,5,1,3374,
      (0x8b0008b1008b9008ba008bd008bf009150091e0092400925009270093100933009360093a0093c0093d0093e0094a009640096e009870099500997009b5009b7009bb009bf009c3009c5009d1009dc009df009e0009e2009ed009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600aa500ab000aba00ad700ae800af200b0300b1700b1c00b2000b2a00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900ba400bb100bb800bbb00bc000bcb00bcc00bcf00bd700bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c9000c9300c9400ca300ca600cb900cc400cd500cda00ce600ce800cee00cf000cf200d0300d0400d0900d0b00d1300d1500d1f00d2400d2700d3000d3300d3400d3b00d3c00d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d740357500d7600d7700d7800d7a00d7b0557c0257d09d7e0a581095830e58515586 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c008730087800879008900089e008a9008ab * 2^3200)⟩,
   ⟨13971969971,2520,5,1,3977582986411388194182,
      0x820008220086b0089e008b100915009250093d0094a0098700997009b7009bb009d4009dc009fd00a1c00a4600ae800af200b2a00b3300b4700b4800b5000b5e00b9900bc000bcf00c0600c1200c1a00c1b00c2200c4300c4a00c8900ce600cf000d0200d0900d1500d1f00d3000d3c00d5900d5e00d6400d6f00d7100d7d00d7f12584⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem group6_ok : ∀ c ∈ group6, c.Valid risk := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def group7 : List Case :=
  [⟨15768033143,2520,5,1,2790264185,
      0x82a00836008400084a0087800879008bd008bf0091e00924009330093a0094a009640098700995009b7009bb009c5009d5009ed00a2300a2d00a9400aba00b0300b2a00b4700b5000b5e00b7f00b9400baa00bf700c1a00c1b00c4300c4a00c7e00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨52379047267,2520,10,1,3795517768224134,
      (0x8ab008b1008b9008ba008bd008bf009150091e0092400925009270093100933009360093a0093c0093d0093e0094a009640096e009870099500997009b5009b7009bb009bf009c3009c5009d1009dc009df009e0009e2009ed009fd009fe00a0300a0b00a0e00a1900a1c00a2300a2d00a3a00a3f00a4600aa500ab000aba00ad700ae800af200b0300b1700b1c00b2000b2a00b2f00b3300b4700b4800b4c00b5000b5e00b5f00b7f00b9300b9900ba400bb100bb800bbb00bc000bcb00bcc00bcf00bd700bf700c0600c1200c1a00c1b00c1d00c2200c4300c4a00c6e00c7e00c8900c8a00c9000c9300c9400ca300ca600cb900cc400cd500cda00ce600ce800cee00cf000cf200d0300d0400d0900d0b00d1300d1500d1f00d2400d2700d3000d3300d3400d3b00d3c00d4300d4500d4900d4b00d4d00d5400d5600d5700d5800d5900d5d00d5e00d5f00d6000d6100d6400d6600d6800d6900d6c00d6d00d6e00d6f00d7000d7100d7300d740357500d7600d7700d7800d7a00d7b0557c0257d09d7e0a581095830e58515586 * 2^0 +
      0x80600807008080080f00810008110081200816008190081a0081e0082000822008260082a008320083400836008380083c0084a0084c008530086c008730087800879008900089e008a9 * 2^3200)⟩,
   ⟨168749965921,420,5,1,4164753428461235723559783814,
      0x86a008780089e008bd009360093a0093d0098700995009c1009e0009e200a0300a1900a2300a3f00a7200b1c00b4c00b5000b5e00bb800bcf00c0600c4a00c9300ca600cd500d3400d3c00d4d00d5800d5900d5e00d6000d6300d6500d6800d7300d7500d7800d7c00d7d00d7e00d7f00d8000d8100d8300d8400d8544d86⟩,
   ⟨546668492677,27720,2,1,3795517766126982,
      0x8080080d008110082000822008260082d00844008480084c0084d00850008570085b0085d0086b0086f008880088c0089e0089f008a0008a1008ad008b1008cf008d2008fe0090c009150091b0091c00925009390093d009400094a009650098e00997009b7009bb009c6009d4009dc009fd00a0100a1c00a2f00a3600a4200a4600a5b00a6700a6d00a7d00a7f00a8700ab600abd00ad600add00ae800af200afe00b2a00b3300b4800b5000b5600b5900b5e00b8900b9900ba800baf00bb000bbe00bc000c0600c1200c1a00c1b00c2200c2900c4a00c8900c9000c9600ce600cf000cfa00d0200d0900d1500d1600d1f00d3000d3600d3c00d5500d5900d5e00d6400d6f00d7100d7600d7d00d7f24d84⟩,
   ⟨2104693430669,27720,5,1,2361187036952590830982,
      0x80b008210082a0083600840008440084a008570085b0086f00878008790088200888008a1008a4008b4008bd008bf008c1008c6008cf008d5008dc008fc009070091a0091b0092b009390093a0094a0095400964009680096900987009ae009af009b7009bb009c6009d5009d8009ea009eb009f100a0400a2000a2900a2d00a3200a3e00a5e00a6800a6b00a7f00a9400aba00abd00abf00ac900ad600af600b1e00b2a00b5000b6200b6500b6b00b7f00b8c00b9400baa00bf700c1a00c2000c2900c4300c4a00c5f00c6900c7100c7e00c9300cc000ced00cf000cf500d0c00d1700d1f00d2000d2100d2700d2b00d3000d3100d3400d3b00d4000d4b00d5100d5400d5600d5e00d6400d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d8448d8500d86⟩,
   ⟨2232578641663,2520,10,1,3629141382,
      0x8190085e00890008b1008ba00909009150092a009360093c00942009870099500997009e0009fd00a0300a1900a1c00a2300a4600a7200ad700b1c00b3300b4c00b5e00b9900bb800bcc00bcf00bd700bf400c0600c1200c3300c4a00c8500c8a00ca600cb900cd500d0400d1500d2400d2700d3400d3c00d4d00d5800d5900d5e00d6000d6100d6300d6500d6800d6c00d7100d7300d7600d7800d7c00d7e00d7f00d8300d8567586⟩,
   ⟨8737481256739,2520,5,1,3923395671296812535174,
      0x82000822008260084c0089e008b100915009250093d0094a0098700997009b7009bb009c5009dc009ed009fd00a1c00a4600ae800af200b2a00b3300b4700b4800b5000b5e00b9900bc000bcf00c0600c1200c1a00c1b00c2200c4300c4a00c8900ce600cf000d0200d0900d1500d1f00d3000d3c00d5900d5e00d6400d6f00d7100d7600d7d00d7f12584⟩,
   ⟨10052678938039,420,11,1,3474460363476358,
      0x936009870099500a1900a2300bb800ca600d3400d6000d7300d7800d7c00d7e00d7f00d8300d8522586⟩,
   ⟨31280679788951,27720,2,1,3795517768224134,
      0x848008d20093c0099500a1900a5b00a8700af200b4800bb100bcc00bd700cd500cf500d1300d4400d4900d5d00d6000d6e00d7000d7a00d810c583⟩,
   ⟨42166482463639,2520,10,1,3795517768224134,
      0x8780087e00890008ba008bd009090091500927009360093a0093c0093e009640098700995009b7009bf009e0009fd00a0300a1900a2300a7200ad700b1c00b3300b9900bb800bc000bcc00bcf00bd700bf700c0600c1200c1a00c2200c3300c8500ca600cb900cd500cf200d1500d2400d3400d3b00d3c00d4d00d5600d5800d5900d6000d6300d6800d6c00d7100d7300d7400d7600d7800d7c00d7e00d7f00d8300d8567586⟩,
   ⟨45920153384867,27720,5,1,2051,
      0x8080080d008110082000822008260082d00844008480084c0084d00850008570085b0086b0086f008880088c0089e0089f008a0008a1008ad008b1008cf008d2008fe0090c009150091b0091c00925009390093d009400094a009650098e00997009b7009bb009c6009d4009dc009fd00a0100a1c00a2f00a3600a4200a4600a5b00a6700a6d00a7d00a7f00a8700ab600abd00ad600add00ae800af200afe00b2a00b3300b4800b5000b5600b5900b5e00b8900b9900ba800baf00bb000bbe00bc000c0600c1200c1a00c1b00c2200c2900c4a00c8900c9000c9600ce600cf000cfa00d0200d0900d1500d1600d1f00d3000d3600d3c00d5500d5900d5e00d6400d6f00d7100d7600d7d00d7f24d84⟩,
   ⟨9460375336977361,2520,5,1,2767194926,
      0x82a008360084a0087800879008b1008bd008bf008c6009070091e00924009330093a0093c0094a00964009870099500997009ae009b7009bb009c5009ed00a2300a2d00aba00b0300b2a00b5000b5e00b7f00b9400bcc00bf700c1a00c1b00c4300c4a00c7e00c8a00c9300c9400ca600cf000d1f00d2700d3000d3400d3b00d4500d4b00d5400d5600d5e00d6000d6400d6900d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d842458500d86⟩,
   ⟨2519545342349331183143,27720,5,1,3923395671296812535174,
      0x8a0008bc008c1008cf008da0093600940009650097d00995009bb009eb00a0900b1600b4c00bb800c4700c6e00cda00d4300d5d0b581⟩,
   ⟨38488154120055537150068589763279,27720,5,1,3292747612674923187590,
      0x8210082a0083600840008440084a008570085b008600086e0086f00879008810088200888008a0008a1008a4008b4008bf008c1008c6008cf008d5008dc008fc009070091a0091b0092b009390094a009540096500968009690098700995009ae009af009b7009bb009c6009d5009d8009eb009f100a0400a2000a2d00a3200a5e00a6800a6b00a6d00a7f00a9400aa600aba00abd00abf00ac900ad600af600b1e00b2a00b5000b5e00b6200b6500b6b00b7f00b8c00b9400baa00c1a00c1b00c2000c2900c4300c4a00c5f00c6600c6900c7100c7e00c9300cd100ced00cf000cf500cfa00d0c00d1700d1f00d2000d2700d3000d3100d3400d3b00d4000d4b00d5100d5400d5600d5e00d6000d6400d6900d6b00d6d00d6f00d7000d7300d7600d7700d7800d7a00d7d00d7e00d8000d8448d8500d86⟩,
   ⟨6113142872404227834840443898241613032969,27720,2,1,3979888838216697007494,
      0x8210082d008500085b0085e0086a0086f0087e0088c00890008980089f008a1008a4008a9008ad008b1008ba008c1008fe008ff009090090c009150091a0091b0091c00927009360093c0093e00940009680098700995009970099b009b7009bf009c1009d8009e0009e2009f1009fd00a0300a0400a0e00a1900a2300a3600a3a00a6b00a6d00a7200ab900abf00ac900ad600ad700add00af600b1c00b4c00b5000b5900b5a00b5e00b8700b8900ba800bb100bb800bbe00bc000bcc00bf400bf800c0600c0e00c1200c1300c1a00c2200c3300c3800c7300c7a00c8500c8a00c9300c9600ca600cb900cd500cf200cfa00d0300d1300d1500d1600d1900d2000d2200d2400d2700d2d00d3100d3400d3b00d3c00d4400d4d00d5100d5600d5700d5800d5900d6000d6100d6300d6500d6800d6b00d6c00d7000d7100d7300d7400d7600d7800d7c00d7d00d7e00d7f00d8100d8300d8400d85ced86⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem group7_ok : ∀ c ∈ group7, c.Valid risk := by decide +kernel

private def solved : List Case := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7

private theorem solved_ok : ∀ c ∈ solved, c.Valid risk := by
  intro c h
  simp only [solved,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact group0_ok c h
  · exact group1_ok c h
  · exact group2_ok c h
  · exact group3_ok c h
  · exact group4_ok c h
  · exact group5_ok c h
  · exact group6_ok c h
  · exact group7_ok c h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem split :
    ∀ q ∈ candidates, 11 < q → q ∈ previous ∨ q ∈ solved.map Case.q ∨ q ∈ exceptions := by
  decide +kernel

theorem almost_all (q a b : ℕ) (hq : q.Prime) (gt : 11 < q) (he : q ∉ exceptions) :
    Realized (11^a*q^b) := by
  by_contra bad
  obtain ⟨t,hx,hb,_⟩ := Pair.obstruction (p:=11) (q:=q) (by decide) hq gt.ne bad
  have hm := within (X:=a+t+1) ⟨hq,gt.ne,hx,hb⟩
  rcases split q hm gt with hp|hs|ha
  · exact bad (earlier hp a b)
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
    exact bad (use_case risk_sound c (solved_ok c hc) hq gt.ne a b)
  · exact he ha

end A162657.Eleven

/-!
# A half-integral multiplier for two-prime denominators

The number H below has abundancy 11/2 (see OEIS A159271).
An extra odd prime r pays for the factor 2. The multipliers r and rH
give consecutive shifts. A test on a composite cofactor suffices to
produce a suitable r, with no primality or factorization assumption
on that cofactor.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven
open Finset ArithmeticFunction

def H : ℕ := 4790353503056914966118400000

private theorem weightH : sigma 1 H = 11*(H/2) := by
  let y := 5515016628959087142215009295696729892959560653423130914315099526
  have hm : (unpack 256 y).m = H := by decide +kernel
  have hw : (unpack 256 y).w = 11*(H/2) := by decide +kernel
  exact (congrArg (sigma 1) hm.symm).trans ((sound 256 y).2.trans hw)

private theorem paidH {z : ℕ} (he : 2 ∣ z) : H ∣ z * sigma 1 H := by
  rw [weightH]
  obtain ⟨k,hk⟩ := he
  refine ⟨k*11,?_⟩
  rw [hk,show (2*k)*(11*(H/2)) = (2*(H/2))*(k*11) by ring,
    Nat.mul_div_cancel' (show 2 ∣ H by decide)]

theorem half_even {q a b : ℕ} (hq : q.Prime) (hne : 11 ≠ q)
    (hc : Nat.Coprime (11*q) H) (he : 2 ∣ b+1) : Realized (11^a*q^b) := by
  have ho := hq.odd_of_ne_two (fun h => by
    rw [h] at hc; exact (by decide : ¬ Nat.Coprime (11*2) H) hc)
  have hd : 2 ∣ (∑ i ∈ range 2,q^i) := by
    obtain ⟨k,hk⟩ := ho
    rw [sum_range_succ,sum_range_one,pow_zero,pow_one,hk]
    omega
  refine rescue (p:=11) (Z:=H) (s:=1) (w:=H/2) (by decide) hq hne (by decide)
    hc (by rw [pow_one]; exact weightH) (hc.of_dvd_right (by decide)) ?_
    (paidH (hd.trans (geom_multiple he)))
  simpa only [sum_range_one,pow_zero] using hq.not_dvd_one

theorem half_aux {q a b r : ℕ} (hq : q.Prime) (hne : 11 ≠ q)
    (hc : Nat.Coprime (11*q) H) (hr : r.Prime) (hfree : Nat.Coprime (11*H) r)
    (hf : r ∣ ∑ i ∈ range (b+1),q^i) (hu : ¬ q ∣ r+1) :
    Realized (11^a*q^b) := by
  have hp : Nat.Prime 11 := by decide
  have hcr := Nat.coprime_mul_iff_left.mp hfree
  have cr := hcr.1.mul_left ((hq.coprime_iff_not_dvd.mpr (not_dvd_S q b hq)).of_dvd_right hf)
  have hrw : sigma 1 r = r+1 := by
    simpa only [pow_one,sum_range_succ,sum_range_zero,zero_add,pow_zero,add_comm]
      using sigma_one_apply_prime_pow hr (i:=1)
  obtain ⟨s,w,hw,hs⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show r+1 ≠ 0 by omega) 11 hp.ne_one
  have cw := (hp.coprime_iff_not_dvd.mpr hw).mul_left
    ((hq.coprime_iff_not_dvd.mpr hu).of_dvd_right (by rw [hs]; exact dvd_mul_left _ _))
  by_cases h : q ∣ ∑ i ∈ range s,(11:ℕ)^i
  · have he : 2 ∣ r+1 := by
      obtain ⟨k,hk⟩ := hr.odd_of_ne_two (fun h => by
        rw [h] at hfree; exact (by decide : ¬ Nat.Coprime (11*H) 2) hfree)
      omega
    have eq : sigma 1 (r*H) = (r+1)*sigma 1 H := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcr.2.symm,hrw]
    refine rescue (Z:=r*H) (s:=s+1) (w:=w*(H/2)) hp hq hne (mul_pos hr.pos (by decide))
      (cr.mul_right hc) ?_ (cw.mul_right (hc.of_dvd_right (by decide))) ?_ ?_
    · rw [eq,hs,weightH,pow_succ]; ring
    · rw [add_comm s 1,geom_block,Nat.dvd_add_left (h.mul_left _),sum_range_one,pow_zero]
      exact hq.not_dvd_one
    · rw [eq]
      exact mul_dvd_mul hf (paidH he)
  · exact rescue (s:=s) hp hq hne hr.pos cr (hrw.trans hs) cw h (hf.mul_right _)

private theorem sq_one {q N : ℕ} (hn : 0 < N)
    (h : ∀ r : ℕ, r.Prime → r ∣ N → q ∣ r+1) : N^2 ≡ 1 [MOD q] := by
  induction N using Nat.recOnMul with
  | zero => omega
  | one => rw [one_pow]
  | prime p hp =>
    have e := (ZMod.natCast_eq_zero_iff (p+1) q).mpr (h p hp (dvd_refl _))
    rw [Nat.cast_add,Nat.cast_one] at e
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,eq_neg_of_add_eq_zero_left e]
    ring
  | mul u v hu hv =>
    rw [mul_pow]
    have x := hu (Nat.pos_of_mul_pos_right hn) (fun r hr d => h r hr (d.mul_right _))
    have y := hv (Nat.pos_of_mul_pos_left hn) (fun r hr d => h r hr (d.mul_left _))
    simpa only [mul_one] using x.mul y

theorem half_cofactor {q a b N : ℕ} (hq : q.Prime) (hne : 11 ≠ q)
    (hc : Nat.Coprime (11*q) H) (hn : 0 < N) (hfree : Nat.Coprime (11*H) N)
    (hf : N ∣ ∑ i ∈ range (b+1),q^i) (hu : ¬ N^2 ≡ 1 [MOD q]) :
    Realized (11^a*q^b) := by
  by_contra bad
  apply hu
  apply sq_one hn
  intro r hr hd
  exact of_not_not (fun h => bad (half_aux hq hne hc hr (hfree.of_dvd_right hd) (hd.trans hf) h))

structure Row where
  q : ℕ
  f : ℕ
  N : ℕ

def period (q : ℕ) : ℕ := if q = 45319 then 2520 else 27720

def Row.Valid (r : Row) : Prop :=
  let q := r.q
  let f := r.f
  let N := r.N
  Nat.Coprime (11*q) H ∧ ¬ q ∣ risk (period q) ∧
  0 < f ∧ 11 ∣ (q^f-1)/(q-1) ∧
  (∀ j : Fin f, j.val ≠ 0 → ¬11 ∣ (q^j.val-1)/(q-1)) ∧
  (2 ∣ f ∨ 0 < N ∧ Nat.Coprime (11*H) N ∧ N ∣ (q^f-1)/(q-1) ∧ ¬ N^2 ≡ 1 [MOD q])

instance (r : Row) : Decidable r.Valid := by unfold Row.Valid; infer_instance

private def rows : List Row :=
  [⟨1933,10,0⟩,
   ⟨2221,2,0⟩,
   ⟨2357,5,2806919394791⟩,
   ⟨4813,10,0⟩,
   ⟨7477,10,0⟩,
   ⟨33347,10,0⟩,
   ⟨38197,5,193524388370341351⟩,
   ⟨45319,2,0⟩,
   ⟨51853,2,0⟩,
   ⟨69499,11,239000671337463572455535118964492854234500536591⟩,
   ⟨133387,11,162086043168819781644524486902003102844459304758047⟩,
   ⟨601819,5,384689135924571542821⟩,
   ⟨1623931,11,11595335144466292196124748556068664703915312844982766374523151⟩,
   ⟨3148693,5,8935703038633661765815591⟩,
   ⟨15845771,10,0⟩,
   ⟨52982021,5,143268726493152664772965069531⟩,
   ⟨55527473,11,25332988081122083129762343463947832586681603019288315220947720465053752659953⟩,
   ⟨538756213,10,0⟩,
   ⟨795217607,10,0⟩,
   ⟨3336809191,11,15556827843085345765905039789175990227481313368687532544580054786527767552118309022658096277451⟩,
   ⟨48866499161,10,0⟩,
   ⟨520567284043,5,6675976471391439787584869297659049115201955291⟩,
   ⟨3123403704257,11,8033198991375904368950746572123552002049328721827950521563961219116413090996076014120810978380328307382015680412868866758337⟩,
   ⟨3937230404603,11,81379612388008483600355973709246655492048589184930462810830011898976698375767098762439467658802070141791832732915370628460943⟩,
   ⟨18977800907065531,5,2358418404714253938809098302974282471113159481436188259218348351⟩,
   ⟨79787519018560501,5,736846719488738663900103364330680577918449949764135835304998420091⟩,
   ⟨455467221769572743,5,3912333123212381342089361847919831845303809514004602274352987517880691⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem row_ok : ∀ r ∈ rows, r.Valid := by decide +kernel

theorem necessary {q a b : ℕ} (hq : q.Prime) (gt : 11 < q)
    (bad : ¬ Realized (11^a*q^b)) :
    q ∈ exceptions ∧ period q ∣ a+1 ∧ q ∣ (∑ i ∈ range (a+1),(11:ℕ)^i) ∧
    ¬ 2 ∣ b+1 ∧ ¬11 ∣ (∑ i ∈ range (b+1),q^i) := by
  have hm : q ∈ exceptions := of_not_not (fun he => bad (almost_all q a b hq gt he))
  refine ⟨hm,?_⟩
  rw [show exceptions = rows.map Row.q by decide +kernel] at hm
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hc,hrisk,hf,hdiv,hmin,alt⟩ := row_ok r hr
  have odd : ¬ 2 ∣ b+1 := fun he => bad (half_even hq gt.ne hc he)
  have rem : ¬ 11 ∣ (∑ i ∈ range (b+1),r.q^i) := by
    intro div
    have dv := period_divisor hq hf hdiv hmin div
    rcases alt with he | ⟨hn,hfree,hd,hu⟩
    · exact odd (he.trans dv)
    · rw [← Nat.geomSum_eq hq.two_le] at hd
      exact bad (half_cofactor hq gt.ne hc hn hfree (hd.trans (geom_multiple dv)) hu)
  obtain ⟨t,hx,hb,ht⟩ := Pair.obstruction (p:=11) (q:=r.q) (by decide) hq gt.ne bad
  have tz : t = 0 := by
    by_contra h
    exact rem (ht (Nat.pos_of_ne_zero h))
  rw [tz,add_zero] at hx hb
  have hk : period r.q ∈ ([12,60,420,2520,27720] : List ℕ) := by
    unfold period; split <;> decide
  exact ⟨risk_sound ⟨hq,gt.ne,hx,hb⟩ hk hrisk,hx,odd,rem⟩

end A162657.Eleven

theorem OMA.solution : OMA.R_oeis_a162657_R1_H2_R2_H2_R1.H1 := by
  intro p q a b hp hq lt exc hs
  by_cases small : p ≤ 7
  · exact .inl (A162657.Pair.ordered hp hq lt exc small a b)
  have eq : p = 11 := by
    interval_cases p <;> first | rfl | norm_num at hp
  subst p
  by_cases good : A162657.Realized (11^a*q^b)
  · exact .inl good
  exact .inr ⟨rfl,A162657.Eleven.necessary hq lt good⟩
